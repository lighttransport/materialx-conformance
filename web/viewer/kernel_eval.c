/* WASM evaluation kernel for the EXT-001 error explorer.
 *
 * Two evaluator families over the (c = cosine at the microfacet, alpha) grid:
 *   legacy  - direct binary32 chain (sqrt/subs/div) as in the original GGX/Fresnel
 *             code, plus its *factorwise relative* error envelope;
 *   certified - EXT-001 piecewise binary32 Chebyshev surrogates (the generated
 *             cert_surrogate_table.h), whose per-piece error budget is uniform.
 *
 * The reference is a double evaluation of the same exact denotation.  This is a
 * kernel-analysis demo only: no rendering, no shading, no sampling.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "cert_surrogate_table.h"

#define MAX_N 96
#define U32 5.9604644775390625e-8f  /* 2^-24 */
static float g_err_legacy[MAX_N * MAX_N];
static float g_err_cert[MAX_N * MAX_N];
static float g_env_legacy[MAX_N * MAX_N];
static float g_env_cert[MAX_N * MAX_N];
static float g_ref[MAX_N * MAX_N];

/* exact (binary64) Fresnel reflectance, eta = n_incident/n_transmitted */
static double fres_ref(double c, double eta) {
    double t2 = 1.0 - eta * eta * (1.0 - c * c);
    if (t2 <= 0.0) return 1.0;
    double t = sqrt(t2);
    double rs = (eta * c - t) / (eta * c + t);
    double rp = (c - eta * t) / (c + eta * t);
    return 0.5 * (rs * rs + rp * rp);
}

/* the original binary32 evaluation: cancellation in (eta*c - t) and sqrt(1-s) */
static float fres_legacy(float c, float eta) {
    float s = eta * eta * (1.0f - c * c);
    if (s >= 1.0f) return 1.0f;
    float t = sqrtf(1.0f - s);
    float rs = (eta * c - t) / (eta * c + t);
    float rp = (c - eta * t) / (c + eta * t);
    return (rs * rs + rp * rp) * 0.5f;
}

/* EXT-001 surrogate Fresnel (mirrors lightrt certified_bsdf.h) */
static float fres_cert(float c, float eta) {
    int entering = eta <= 1.0f;
    const char *tag = entering
        ? (fabsf(eta - 0.6666667f) < fabsf(eta - 0.625f) ? "enter15" : "enter16")
        : (fabsf(eta - 1.5f) < fabsf(eta - 1.6f) ? "exit15" : "exit16");
    char name[32];
    const cert_surrogate_piece *p = 0;
    if (entering) {
        if (c < 0.3f) snprintf(name, sizeof name, "fres_%s_a", tag);
        else if (c < 0.6f) snprintf(name, sizeof name, "fres_%s_b", tag);
        else snprintf(name, sizeof name, "fres_%s_c", tag);
        for (int i = 0; i < CERT_SURROGATE_COUNT; ++i)
            if (!strcmp(cert_surrogate_pieces[i].name, name)) p = &cert_surrogate_pieces[i];
        return p ? cert_surrogate_eval(p, c) : 0.0f;
    }
    float ccrit = sqrtf(fmaxf(0.0f, 1.0f - 1.0f / (eta * eta)));
    if (c <= ccrit) return 1.0f;
    if (c < ccrit + 0.05f) {
        snprintf(name, sizeof name, "delta_%s", tag);
        for (int i = 0; i < CERT_SURROGATE_COUNT; ++i)
            if (!strcmp(cert_surrogate_pieces[i].name, name)) p = &cert_surrogate_pieces[i];
        return p ? 1.0f - cert_surrogate_eval(p, sqrtf(c - ccrit)) : 1.0f;
    }
    snprintf(name, sizeof name, c < 0.9f ? "fres_%s_a" : "fres_%s_b", tag);
    for (int i = 0; i < CERT_SURROGATE_COUNT; ++i)
        if (!strcmp(cert_surrogate_pieces[i].name, name)) p = &cert_surrogate_pieces[i];
    return p ? cert_surrogate_eval(p, c) : 0.0f;
}

/* Smith Lambda: legacy cancellation vs non-cancelling surrogate */
static double lam_ref(double mu, double alpha) {
    double lv = sqrt(alpha * alpha + (1.0 - alpha * alpha) * mu * mu);
    return alpha * alpha * (1.0 - mu * mu) / (2.0 * mu * (lv + mu));
}
static float lam_legacy(float mu, float alpha) {
    float lv = sqrtf(alpha * alpha + (1.0f - alpha * alpha) * mu * mu);
    return (lv - mu) / (2.0f * mu); /* cancellation at small alpha */
}
static const cert_surrogate_piece *piece(const char *name) {
    for (int i = 0; i < CERT_SURROGATE_COUNT; ++i)
        if (!strcmp(cert_surrogate_pieces[i].name, name)) return &cert_surrogate_pieces[i];
    return 0;
}
static float demo_smith_lambda(float x) {
    if (!(x > 0.0f)) return 0.0f;
    if (x <= 1.0f) return cert_surrogate_eval(piece("lambda_0_1"), x);
    if (x <= 4.0f) return cert_surrogate_eval(piece("lambda_1_4"), x);
    float t = 1.0f / x;
    return 0.5f * x - 0.5f + cert_surrogate_eval(piece("lambda_tail_r"), t) / x;
}
static float lam_cert(float mu, float alpha) {
    float x = alpha * sqrtf(fmaxf(0.0f, 1.0f - mu * mu)) / mu;
    return demo_smith_lambda(x);
}
static float ratio_of(float lv, float ll) {
    return (1.0f + lv) / (1.0f + lv + ll);
}

/* Fill grid arrays. Mode 0: uniform c in [1/64,1] (benign dyadic directions).
 * Mode 1: critical-angle zoom -- c = c_crit + Delta, Delta log-spaced 1e-8..6e-2.
 * Mode 2: full log-spaced c axis -- for eta > 1 the first half of the axis is
 * log-spaced from 1/64 to c_crit and the second half zooms into the critical
 * sliver, so grazing and critical-angle errors appear in the same heatmap;
 * for eta <= 1 the whole axis is log-spaced from 1e-4 to 1.  y is alpha in
 * [1/16,1] in every mode. */
static int grid_impl(double eta, double mu_view, int n, int mode) {
    if (n < 2 || n > MAX_N) return 0;
    double ccrit = eta > 1.0 ? sqrt(fmax(0.0, 1.0 - 1.0 / (eta * eta))) : 0.0;
    for (int j = 0; j < n; ++j) {
        double alpha = 0.0625 + (1.0 - 0.0625) * j / (double)(n - 1);
        float af = (float)alpha;
        for (int i = 0; i < n; ++i) {
            double t = i / (double)(n - 1);
            double c = mode == 1
                ? (eta > 1.0 ? ccrit + pow(10.0, -8.0 + 6.22 * t)
                             : pow(10.0, -4.0 + 4.0 * t))
                : mode == 2
                    ? (eta > 1.0
                        ? (t < 0.5 ? 0.015625 * pow(ccrit / 0.015625, 2.0 * t)
                                   : ccrit + pow(10.0, -8.0 + 6.22 * (2.0 * t - 1.0)))
                        : pow(10.0, -4.0 + 4.0 * t))
                    : 0.015625 + (1.0 - 0.015625) * t;
            float cf = (float)c;
            double sv = sqrt(fmax(0.0, 1.0 - mu_view * mu_view));
            double sh = sqrt(fmax(0.0, 1.0 - c * c));
            double vl = 2.0 * c * (sv * sh + mu_view * c) - mu_view;
            double mu_l = fmin(1.0, fmax(0.015625, vl));
            double ref = fres_ref(c, eta) *
                ratio_of((float)lam_ref(mu_view, alpha), (float)lam_ref(mu_l, alpha));
            float legacy = fres_legacy(cf, (float)eta) *
                ratio_of(lam_legacy((float)mu_view, af), lam_legacy((float)mu_l, af));
            float certified = fres_cert(cf, (float)eta) *
                ratio_of(lam_cert((float)mu_view, af), lam_cert((float)mu_l, af));
            int k = j * n + i;
            g_ref[k] = (float)ref;
            g_err_legacy[k] = fabsf(legacy - (float)ref);
            g_err_cert[k] = fabsf(certified - (float)ref);
            /* factorwise relative envelope: 1/c^2 + 1/Delta + 4/alpha^2, in ulps,
             * clipped for display.  The certified envelope is the measured
             * per-piece bound plus a few roundings -- it does not grow. */
            double delta = 1.0 - eta * eta * (1.0 - c * c);
            double legacy_env = U32 * (1.0 / (c * c) + 1.0 / fmax(1e-6, fabs(delta)) +
                                       4.0 / (alpha * alpha));
            g_env_legacy[k] = (float)fmin(1e4, legacy_env);
            g_env_cert[k] = 1.67e-4f + 8.0f * U32;
        }
    }
    return n;
}

int grid_eval(double eta, double mu_view, int n) { return grid_impl(eta, mu_view, n, 0); }
int grid_eval_zoom(double eta, double mu_view, int n) { return grid_impl(eta, mu_view, n, 1); }
int grid_eval_log(double eta, double mu_view, int n) { return grid_impl(eta, mu_view, n, 2); }

/* Live worst-case probe: log-spaced Delta at the critical angle (exiting) or
 * grazing c (entering). Fills Delta, legacy error and certified error arrays. */
static float g_probe_d[MAX_N], g_probe_legacy[MAX_N], g_probe_cert[MAX_N];
int critical_probe(double eta, int count) {
    if (count < 2 || count > MAX_N) return 0;
    double ccrit = eta > 1.0 ? sqrt(fmax(0.0, 1.0 - 1.0 / (eta * eta))) : 0.0;
    for (int i = 0; i < count; ++i) {
        double t = i / (double)(count - 1);
        double d = eta > 1.0 ? pow(10.0, -8.0 + 8.0 * t) : pow(10.0, -4.0 + 4.0 * t);
        double c = eta > 1.0 ? fmin(1.0, ccrit + d) : d;
        double exact = fres_ref(c, eta);
        float legacy = fres_legacy((float)c, (float)eta);
        float certified = fres_cert((float)c, (float)eta);
        g_probe_d[i] = (float)d;
        g_probe_legacy[i] = fabsf(legacy - (float)exact);
        g_probe_cert[i] = fabsf(certified - (float)exact);
    }
    return count;
}

float *probe_d_ptr(void) { return g_probe_d; }
float *probe_legacy_ptr(void) { return g_probe_legacy; }
float *probe_cert_ptr(void) { return g_probe_cert; }
float *err_legacy_ptr(void) { return g_err_legacy; }
float *err_cert_ptr(void) { return g_err_cert; }
float *env_legacy_ptr(void) { return g_env_legacy; }
float *env_cert_ptr(void) { return g_env_cert; }
float *ref_ptr(void) { return g_ref; }
