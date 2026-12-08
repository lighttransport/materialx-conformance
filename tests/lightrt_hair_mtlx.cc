// LightRT's minimal Chiang hair .mtlx reader (common/hair_mtlx.hh): constant
// inputs, nodedef defaults, upstream chiang_hair_roughness /
// chiang_hair_absorption_from_color / deon_hair_absorption_from_melanin nodes,
// nodegraphs (interfacename, graph outputs, folded math) and rejection of
// unsupported documents (varying sources, cycles, dangling references).
#include "common/hair_mtlx.hh"

#include <cmath>
#include <cstdio>
#include <string>

using namespace lightrt_common;
using hair_chiang::Params;

static int fails = 0;
static void check(bool ok, const char *what) {
  std::printf("%-58s %s\n", what, ok ? "ok" : "FAIL");
  if (!ok) ++fails;
}
static bool eq(double a, double b) { return std::fabs(a - b) <= 1e-12 * std::fmax(1.0, std::fabs(b)); }
static bool eq3(const double *a, double x, double y, double z) {
  return eq(a[0], x) && eq(a[1], y) && eq(a[2], z);
}

int main() {
  std::string err;
  {
    const char *doc = R"(<?xml version="1.0"?>
<materialx version="1.39">
  <!-- constant inputs -->
  <chiang_hair_bsdf name="hair" type="BSDF">
    <input name="tint_R" type="color3" value="0.9, 0.8, 0.7" />
    <input name="tint_TT" type="color3" value="0.5,0.4,0.3"/>
    <input name="tint_TRT" type="color3" value="1, 0.5, 0.25" />
    <input name="ior" type="float" value="1.6" />
    <input name="roughness_R" type="vector2" value="0.11, 0.12" />
    <input name="roughness_TT" type="vector2" value="0.03, 0.04" />
    <input name="roughness_TRT" type="vector2" value="0.31, 0.32" />
    <input name="cuticle_angle" type="float" value="0.52" />
    <input name="absorption_coefficient" type="vector3" value="0.1, 0.2, 0.3" />
  </chiang_hair_bsdf>
</materialx>)";
    Params p;
    const bool ok = hair_mtlx::loadChiangHair(doc, p, err);
    check(ok && eq3(p.tintR, 0.9, 0.8, 0.7) && eq3(p.tintTT, 0.5, 0.4, 0.3) &&
              eq3(p.tintTRT, 1, 0.5, 0.25) && eq(p.ior, 1.6) && eq(p.vR, 0.11) &&
              eq(p.sR, 0.12) && eq(p.vTT, 0.03) && eq(p.sTT, 0.04) && eq(p.vTRT, 0.31) &&
              eq(p.sTRT, 0.32) && eq(p.cuticle, 0.52) && eq3(p.absorption, 0.1, 0.2, 0.3),
          "constant inputs");
  }
  {
    Params p, d;
    const bool ok = hair_mtlx::loadChiangHair(
        "<materialx><chiang_hair_bsdf name=\"h\" type=\"BSDF\"/></materialx>", p, err);
    check(ok && eq3(p.tintR, 1, 1, 1) && eq(p.ior, 1.55) && eq(p.vR, 0.1) && eq(p.sTT, 0.05) &&
              eq(p.vTRT, 0.2) && eq(p.cuticle, 0.5) && eq3(p.absorption, 0, 0, 0) &&
              eq(d.vTT, p.vTT),
          "nodedef defaults (ND_chiang_hair_bsdf)");
  }
  {
    const char *doc = R"(<materialx version="1.39">
  <chiang_hair_roughness name="rough" type="multioutput">
    <input name="longitudinal" type="float" value="0.35" />
    <input name="azimuthal" type="float" value="0.45" />
    <input name="scale_TRT" type="float" value="1.5" />
  </chiang_hair_roughness>
  <chiang_hair_absorption_from_color name="absc" type="vector3">
    <input name="color" type="color3" value="0.6, 0.3, 0.1" />
    <input name="azimuthal_roughness" type="float" value="0.45" />
  </chiang_hair_absorption_from_color>
  <chiang_hair_bsdf name="hair" type="BSDF">
    <input name="roughness_R" type="vector2" nodename="rough" output="roughness_R" />
    <input name="roughness_TT" type="vector2" nodename="rough" output="roughness_TT" />
    <input name="roughness_TRT" type="vector2" nodename="rough" output="roughness_TRT" />
    <input name="absorption_coefficient" type="vector3" nodename="absc" />
  </chiang_hair_bsdf>
</materialx>)";
    Params p, w;
    const bool ok = hair_mtlx::loadChiangHair(doc, p, err);
    hair_chiang::roughnessFromArtist(0.35, 0.45, 0.5, 1.5, w);
    const double c[3] = {0.6, 0.3, 0.1};
    double a[3];
    hair_chiang::absorptionFromColor(c, 0.45, a);
    check(ok && eq(p.vR, w.vR) && eq(p.sR, w.sR) && eq(p.vTT, w.vTT) && eq(p.sTT, w.sTT) &&
              eq(p.vTRT, w.vTRT) && eq(p.sTRT, w.sTRT) && eq3(p.absorption, a[0], a[1], a[2]),
          "chiang_hair_roughness + absorption_from_color upstream");
    // Independent values (Python) for the same graph.
    check(ok && eq(p.vR, 0.12501174689098513) && eq(p.vTRT, 0.2812764305047165),
          "upstream roughness vs independent values");
  }
  {
    const char *doc = R"(<materialx>
  <deon_hair_absorption_from_melanin name="mel" type="vector3">
    <input name="melanin_concentration" type="float" value="0.8" />
    <input name="melanin_redness" type="float" value="0.1" />
  </deon_hair_absorption_from_melanin>
  <chiang_hair_bsdf name="hair" type="BSDF">
    <input name="absorption_coefficient" type="vector3" nodename="mel" />
  </chiang_hair_bsdf>
</materialx>)";
    Params p;
    const bool ok = hair_mtlx::loadChiangHair(doc, p, err);
    check(ok && eq3(p.absorption, 0.6370159046380454, 1.0739787925056745, 2.153427580885306),
          "deon_hair_absorption_from_melanin upstream");
  }
  {
    Params p;
    bool r1 = hair_mtlx::loadChiangHair("<materialx></materialx>", p, err);
    bool r2 = hair_mtlx::loadChiangHair(
        "<materialx><chiang_hair_bsdf name=\"h\"><input name=\"bogus\" value=\"1\"/>"
        "</chiang_hair_bsdf></materialx>", p, err);
    bool r3 = hair_mtlx::loadChiangHair(
        "<materialx><chiang_hair_roughness name=\"r\"><input name=\"longitudinal\" "
        "nodename=\"x\"/></chiang_hair_roughness><chiang_hair_bsdf name=\"h\">"
        "<input name=\"roughness_R\" nodename=\"r\"/></chiang_hair_bsdf></materialx>", p, err);
    bool r4 = hair_mtlx::loadChiangHair(
        "<materialx><chiang_hair_bsdf name=\"h\"><input name=\"roughness_R\" "
        "nodename=\"r\"/></chiang_hair_bsdf></materialx>", p, err);
    check(!r1 && !r2 && !r3 && !r4, "rejects: no node / unknown input / non-const / dangling");
  }
  {
    // Nodegraph: interface inputs, folded math, graph outputs, the hair helper nodes.
    const char *doc = R"(<?xml version="1.0"?>
<materialx version="1.39">
  <nodegraph name="NG_hair">
    <input name="base_rough" type="float" value="0.2" />
    <input name="dye" type="color3" value="0.5, 0.25, 0.125" />
    <multiply name="rough2" type="float">
      <input name="in1" type="float" interfacename="base_rough" />
      <input name="in2" type="float" value="2" />
    </multiply>
    <chiang_hair_roughness name="r" type="multioutput">
      <input name="longitudinal" type="float" nodename="rough2" />
      <input name="azimuthal" type="float" interfacename="base_rough" />
    </chiang_hair_roughness>
    <multiply name="tinted" type="color3">
      <input name="in1" type="color3" interfacename="dye" />
      <input name="in2" type="float" value="2" />
    </multiply>
    <chiang_hair_absorption_from_color name="abs" type="vector3">
      <input name="color" type="color3" nodename="tinted" />
      <input name="azimuthal_roughness" type="float" interfacename="base_rough" />
    </chiang_hair_absorption_from_color>
    <output name="out_rR" type="vector2" nodename="r" output="roughness_R" />
    <output name="out_rTRT" type="vector2" nodename="r" output="roughness_TRT" />
    <output name="out_abs" type="vector3" nodename="abs" />
  </nodegraph>
  <constant name="k_ior" type="float">
    <input name="value" type="float" value="1.6" />
  </constant>
  <subtract name="cut" type="float">
    <input name="in1" type="float" value="0.6" />
    <input name="in2" type="float" value="0.05" />
  </subtract>
  <chiang_hair_bsdf name="hair" type="BSDF">
    <input name="roughness_R" type="vector2" nodegraph="NG_hair" output="out_rR" />
    <input name="roughness_TRT" type="vector2" nodegraph="NG_hair" output="out_rTRT" />
    <input name="absorption_coefficient" type="vector3" nodegraph="NG_hair" output="out_abs" />
    <input name="ior" type="float" nodename="k_ior" />
    <input name="cuticle_angle" type="float" nodename="cut" />
  </chiang_hair_bsdf>
</materialx>)";
    Params p;
    const bool ok = hair_mtlx::loadChiangHair(doc, p, err);
    Params w;
    hair_chiang::roughnessFromArtist(0.4, 0.2, 0.5, 2.0, w);
    double c[3] = {1.0, 0.5, 0.25}, a[3];
    hair_chiang::absorptionFromColor(c, 0.2, a);
    check(ok && eq(p.vR, w.vR) && eq(p.sR, w.sR) && eq(p.vTRT, w.vTRT) && eq(p.sTRT, w.sTRT) &&
              eq(p.vTT, 0.05) && eq3(p.absorption, a[0], a[1], a[2]) && eq(p.ior, 1.6) &&
              eq(p.cuticle, 0.55),
          "nodegraph: interfacename, math, outputs, hair nodes");
    if (!ok) std::printf("  err: %s\n", err.c_str());
  }
  {
    Params p;
    bool r5 = hair_mtlx::loadChiangHair(
        "<materialx><image name=\"tex\" type=\"float\"><input name=\"file\" type=\"filename\" "
        "value=\"r.png\"/></image><chiang_hair_bsdf name=\"h\"><input name=\"ior\" "
        "nodename=\"tex\"/></chiang_hair_bsdf></materialx>", p, err);
    bool r6 = hair_mtlx::loadChiangHair(
        "<materialx><add name=\"a\" type=\"float\"><input name=\"in1\" nodename=\"b\"/></add>"
        "<add name=\"b\" type=\"float\"><input name=\"in1\" nodename=\"a\"/></add>"
        "<chiang_hair_bsdf name=\"h\"><input name=\"ior\" nodename=\"a\"/></chiang_hair_bsdf>"
        "</materialx>", p, err);
    bool r7 = hair_mtlx::loadChiangHair(
        "<materialx><nodegraph name=\"g\"><output name=\"o\" type=\"float\" nodename=\"x\"/>"
        "</nodegraph><chiang_hair_bsdf name=\"h\"><input name=\"ior\" nodegraph=\"g\" "
        "output=\"o\"/></chiang_hair_bsdf></materialx>", p, err);
    check(!r5 && !r6 && !r7, "rejects: image source / cycle / dangling graph output");
  }
  std::printf("lightrt hair mtlx: %s\n", fails ? "FAILED" : "PASSED");
  return fails ? 1 : 0;
}
