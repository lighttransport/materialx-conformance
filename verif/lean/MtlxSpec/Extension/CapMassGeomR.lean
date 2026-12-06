import Mathlib
import MtlxSpec.Extension.CapMassGeom

/-!
EXT-SUPPORT: EXT-001 — region (interval-parameter) version of the cap-mass box soundness.

`GParamsR` carries intervals `α ∈ [all, alh]`, `μ ∈ [mul, muh]` and enclosures of `sv, sx, sz`
that are valid *for every* `(α, μ)` of the region.  `SafePR` is the pure-`ℚ` leaf predicate with
the endpoint choices that make each bound monotone; `safePR_sound` shows no point of the leaf is bad
for any `(α, μ)` in the region (and gives `S ≥ SloR`, `rl ≤ radial`).

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 4000000

namespace MtlxSpec.LobeError

open Real

structure GParamsR where
  all : ℚ
  alh : ℚ
  mul : ℚ
  muh : ℚ
  rho : ℚ
  svl : ℚ
  svh : ℚ
  sxl : ℚ
  sxh : ℚ
  szl : ℚ
  szh : ℚ

namespace GParamsR

def hl (P : GParamsR) (B : GBox) : ℚ := (1 - B.u1) * (1 + P.szl)
def hh (P : GParamsR) (B : GBox) : ℚ := (1 - B.u0) * (1 + P.szh)
def zl (P : GParamsR) (B : GBox) : ℚ := P.hl B - P.szh
def zh (P : GParamsR) (B : GBox) : ℚ := P.hh B - P.szl
def dd (P : GParamsR) (B : GBox) : ℚ := max 0 (max (P.zl B) (-(P.zh B)))
def ml (P : GParamsR) (B : GBox) : ℚ := max |P.zl B| |P.zh B|
def Nlo (P : GParamsR) (B : GBox) : ℚ :=
  P.alh * P.svh * GParams.tneg B * B.rh + P.all * P.sxl * P.svl + P.hl B * P.mul
def Shi (P : GParamsR) (B : GBox) : ℚ :=
  P.alh ^ 2 * (B.rh ^ 2 + P.sxh ^ 2) + P.hh B ^ 2
    + 2 * max (P.alh ^ 2 * (B.rh * P.sxh * GParams.thi B)) (P.all ^ 2 * (B.rl * P.sxl * GParams.thi B))
def Slo (P : GParamsR) (B : GBox) : ℚ :=
  P.all ^ 2 * (B.rl ^ 2 + P.sxl ^ 2) + P.hl B ^ 2
    + 2 * min (P.alh ^ 2 * (B.rh * P.sxh * GParams.tlo B)) (P.all ^ 2 * (B.rl * P.sxl * GParams.tlo B))

/-- The checkable region-leaf predicate (pure `ℚ`, decidable). -/
def SafeP (P : GParamsR) (B : GBox) : Prop :=
  0 ≤ B.u0 ∧ B.u0 ≤ B.u1 ∧ B.u1 ≤ 1 ∧ 0 ≤ B.a ∧ B.a ≤ B.b ∧ 0 ≤ B.rh ∧
  1 - P.dd B ^ 2 ≤ B.rh ^ 2 ∧ 0 ≤ B.rl ∧ (B.rl ^ 2 ≤ 1 - P.ml B ^ 2 ∨ B.rl = 0) ∧
  0 ≤ P.Nlo B ∧ P.rho ^ 2 * P.Shi B ≤ P.Nlo B ^ 2

instance (P : GParamsR) (B : GBox) : Decidable (P.SafeP B) := by
  unfold SafeP; infer_instance

/-- Real conditions: the region and the enclosures. -/
structure Facts (P : GParamsR) (α μ sv sx sz : ℝ) : Prop where
  hal : 0 < (P.all : ℝ)
  hα1 : (P.all : ℝ) ≤ α
  hα2 : α ≤ (P.alh : ℝ)
  hmul : 0 ≤ (P.mul : ℝ)
  hμ1 : (P.mul : ℝ) ≤ μ
  hμ2 : μ ≤ (P.muh : ℝ)
  hrho : 0 ≤ (P.rho : ℝ)
  hsvl : 0 ≤ (P.svl : ℝ)
  hsv1 : (P.svl : ℝ) ≤ sv
  hsv2 : sv ≤ (P.svh : ℝ)
  hsxl : 0 ≤ (P.sxl : ℝ)
  hsx1 : (P.sxl : ℝ) ≤ sx
  hsx2 : sx ≤ (P.sxh : ℝ)
  hszl : 0 ≤ (P.szl : ℝ)
  hsz1 : (P.szl : ℝ) ≤ sz
  hsz2 : sz ≤ (P.szh : ℝ)

end GParamsR

open GParams GParamsR in
/-- Soundness of one region leaf. -/
theorem safePR_sound (P : GParamsR) (B : GBox) {α μ sv sx sz : ℝ} (F : P.Facts α μ sv sx sz)
    (hs : P.SafeP B) {u ψ : ℝ} (hu0 : (B.u0 : ℝ) ≤ u) (hu1 : u ≤ B.u1)
    (ha : (B.a : ℝ) ≤ ψ) (hb : ψ ≤ B.b) (hπ : ψ ≤ Real.pi) :
    ¬ BadAt α μ P.rho sv sx sz u ψ ∧ ((P.Slo B : ℚ) : ℝ) ≤ Sf α sx sz u ψ ∧
      (B.rl : ℝ) ≤ radial sz u := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hl0, hl1, h7, h8⟩ := hs
  have hu1' : (B.u1 : ℝ) ≤ 1 := by exact_mod_cast h2
  have hu0' : (0 : ℝ) ≤ B.u0 := by exact_mod_cast h0
  have ha0 : (0 : ℝ) ≤ B.a := by exact_mod_cast h3
  have hrh : (0 : ℝ) ≤ B.rh := by exact_mod_cast h5
  have hψ0 : 0 ≤ ψ := le_trans ha0 ha
  have h1u : 0 ≤ 1 - u := by linarith
  have hsz1 := F.hsz1
  have hsz2 := F.hsz2
  have hszl := F.hszl
  -- hz range
  set hz : ℝ := (1 - u) * (1 + sz) with hhz
  have hz0 : 0 ≤ hz := mul_nonneg h1u (by linarith)
  have hzlo : ((P.hl B : ℚ) : ℝ) ≤ hz := by
    unfold GParamsR.hl; push_cast
    exact mul_le_mul (by linarith) (by linarith) (by linarith) h1u
  have hzhi : hz ≤ ((P.hh B : ℚ) : ℝ) := by
    unfold GParamsR.hh; push_cast
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  -- z range and radial bound
  have hzl : ((P.zl B : ℚ) : ℝ) ≤ hz - sz := by
    unfold GParamsR.zl; push_cast
    have : ((P.hl B : ℚ) : ℝ) ≤ hz := hzlo
    linarith [F.hsz2]
  have hzh : hz - sz ≤ ((P.zh B : ℚ) : ℝ) := by
    unfold GParamsR.zh; push_cast
    have : hz ≤ ((P.hh B : ℚ) : ℝ) := hzhi
    linarith [F.hsz1]
  have hdd : ((P.dd B : ℚ) : ℝ) ≤ |hz - sz| := by
    unfold GParamsR.dd; push_cast
    refine max_le (abs_nonneg _) (max_le (le_trans hzl (le_abs_self _)) ?_)
    have := neg_le_abs (hz - sz)
    linarith [hzh]
  have hdd0 : (0 : ℝ) ≤ ((P.dd B : ℚ) : ℝ) := by
    unfold GParamsR.dd; push_cast; exact le_max_left _ _
  have hdd2 : ((P.dd B : ℚ) : ℝ) ^ 2 ≤ (hz - sz) ^ 2 := by
    have := pow_le_pow_left₀ hdd0 hdd 2
    rwa [sq_abs] at this
  have h6' : 1 - ((P.dd B : ℚ) : ℝ) ^ 2 ≤ (B.rh : ℝ) ^ 2 := by exact_mod_cast h6
  have hrad : radial sz u ≤ B.rh := by
    unfold radial
    rw [Real.sqrt_le_iff]
    exact ⟨hrh, by linarith⟩
  have hrad0 : 0 ≤ radial sz u := Real.sqrt_nonneg _
  have hrad2 : radial sz u ^ 2 ≤ (B.rh : ℝ) ^ 2 := pow_le_pow_left₀ hrad0 hrad 2
  -- t = -cos ψ range
  have hm0 : (0 : ℝ) ≤ min (B.a : ℝ) 1 := le_min ha0 (by norm_num)
  have hm1 : min (B.a : ℝ) 1 ≤ 1 := min_le_right _ _
  have hmψ : min (B.a : ℝ) 1 ≤ ψ := le_trans (min_le_left _ _) ha
  have hcos1 : Real.cos ψ ≤ 1 - min (B.a : ℝ) 1 ^ 2 / 2 + 5 * min (B.a : ℝ) 1 ^ 4 / 96 := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi hm0 hπ hmψ
    have hb4 := Real.cos_bound (x := min (B.a : ℝ) 1) (by rw [abs_of_nonneg hm0]; exact hm1)
    rw [abs_of_nonneg hm0] at hb4
    have := (abs_le.1 hb4).2
    linarith
  have htlo : ((tneg B : ℚ) : ℝ) ≤ -Real.cos ψ := by
    unfold tneg tlo mm; push_cast
    refine le_trans (min_le_left _ _) ?_
    linarith
  have htneg0 : ((tneg B : ℚ) : ℝ) ≤ 0 := by
    unfold tneg; push_cast; exact min_le_right _ _
  have hcos2 : 1 - B.b ^ 2 / 2 ≤ Real.cos ψ := by
    have := Real.one_sub_sq_div_two_le_cos (x := ψ)
    nlinarith [hψ0, hb]
  have hthi : -Real.cos ψ ≤ ((thi B : ℚ) : ℝ) := by
    unfold thi; push_cast
    refine le_min ?_ ?_
    · linarith [Real.neg_one_le_cos ψ]
    · linarith
  have hrl0 : (0 : ℝ) ≤ B.rl := by exact_mod_cast hl0
  have hml : |hz - sz| ≤ ((P.ml B : ℚ) : ℝ) := by
    unfold GParamsR.ml; push_cast
    rw [abs_le]
    constructor
    · have := neg_abs_le ((P.zl B : ℚ) : ℝ)
      have := le_max_left |((P.zl B : ℚ) : ℝ)| |((P.zh B : ℚ) : ℝ)|
      linarith
    · have := le_abs_self ((P.zh B : ℚ) : ℝ)
      have := le_max_right |((P.zl B : ℚ) : ℝ)| |((P.zh B : ℚ) : ℝ)|
      linarith
  have hradl : (B.rl : ℝ) ≤ radial sz u := by
    rcases hl1 with h | h
    · have h' : (B.rl : ℝ) ^ 2 ≤ 1 - ((P.ml B : ℚ) : ℝ) ^ 2 := by exact_mod_cast h
      have hz2 : (hz - sz) ^ 2 ≤ ((P.ml B : ℚ) : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hml 2
        rwa [sq_abs] at this
      calc (B.rl : ℝ) = √((B.rl : ℝ) ^ 2) := (Real.sqrt_sq hrl0).symm
        _ ≤ radial sz u := Real.sqrt_le_sqrt (by linarith)
    · have : (B.rl : ℝ) = 0 := by exact_mod_cast h
      rw [this]; exact hrad0
  -- N lower bound
  have hsvl := F.hsvl
  have hsv1 := F.hsv1
  have hsv2 := F.hsv2
  have hsxl := F.hsxl
  have hsx1 := F.hsx1
  have hsx2 := F.hsx2
  have hα1 := F.hα1
  have hα2 := F.hα2
  have hal : 0 < α := lt_of_lt_of_le F.hal hα1
  have hμ1 := F.hμ1
  have hmu : 0 ≤ μ := le_trans F.hmul hμ1
  have hsv0 : 0 ≤ sv := le_trans hsvl hsv1
  have hsx0 : 0 ≤ sx := le_trans hsxl hsx1
  have hall0 : (0 : ℝ) ≤ (P.all : ℝ) := F.hal.le
  have halh0 : (0 : ℝ) ≤ (P.alh : ℝ) := le_trans hall0 (le_trans hα1 hα2)
  have hN : ((P.Nlo B : ℚ) : ℝ) ≤ Nf α μ sv sx sz u ψ := by
    unfold Nf GParamsR.Nlo
    push_cast
    have e1 : α * radial sz u * sv * ((tneg B : ℚ) : ℝ)
        ≤ α * radial sz u * sv * (-Real.cos ψ) :=
      mul_le_mul_of_nonneg_left htlo (by positivity)
    have e2 : (P.alh : ℝ) * (P.svh : ℝ) * ((tneg B : ℚ) : ℝ) * B.rh
        ≤ α * radial sz u * sv * ((tneg B : ℚ) : ℝ) := by
      have hprod : radial sz u * sv ≤ (B.rh : ℝ) * P.svh :=
        mul_le_mul hrad hsv2 hsv0 hrh
      have hprod2 : α * (radial sz u * sv) ≤ (P.alh : ℝ) * ((B.rh : ℝ) * P.svh) :=
        mul_le_mul hα2 hprod (mul_nonneg hrad0 hsv0) halh0
      nlinarith [mul_nonneg (neg_nonneg.2 htneg0) (sub_nonneg.2 hprod2)]
    have e3 : (P.all : ℝ) * P.sxl * P.svl ≤ α * sx * sv := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul hα1 (mul_le_mul hsx1 hsv1 hsvl hsx0) (mul_nonneg hsxl hsvl) hal.le
    have e4 : ((P.hl B : ℚ) : ℝ) * P.mul ≤ hz * μ :=
      mul_le_mul hzlo hμ1 F.hmul hz0
    linarith
  -- S upper bound
  have hS : Sf α sx sz u ψ ≤ ((P.Shi B : ℚ) : ℝ) := by
    unfold Sf GParamsR.Shi
    push_cast
    have hαsq : α ^ 2 ≤ (P.alh : ℝ) ^ 2 := pow_le_pow_left₀ hal.le hα2 2
    have hαsq' : (P.all : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hall0 hα1 2
    have a1 : α ^ 2 * (radial sz u ^ 2 + sx ^ 2)
        ≤ (P.alh : ℝ) ^ 2 * ((B.rh : ℝ) ^ 2 + (P.sxh : ℝ) ^ 2) := by
      have : sx ^ 2 ≤ (P.sxh : ℝ) ^ 2 := pow_le_pow_left₀ hsx0 hsx2 2
      exact mul_le_mul hαsq (by linarith) (by positivity) (by positivity)
    have a2 : hz ^ 2 ≤ (((P.hh B : ℚ) : ℝ)) ^ 2 := pow_le_pow_left₀ hz0 hzhi 2
    have a3 : α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) ≤
        max ((P.alh : ℝ) ^ 2 * ((B.rh : ℝ) * P.sxh * ((thi B : ℚ) : ℝ)))
          ((P.all : ℝ) ^ 2 * ((B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ))) := by
      have b1 : radial sz u * sx * (-Real.cos ψ) ≤ radial sz u * sx * ((thi B : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hthi (mul_nonneg hrad0 hsx0)
      have b2 : radial sz u * sx ≤ (B.rh : ℝ) * P.sxh := mul_le_mul hrad hsx2 hsx0 hrh
      have b2' : (B.rl : ℝ) * P.sxl ≤ radial sz u * sx := mul_le_mul hradl hsx1 hsxl hrad0
      rcases le_total 0 ((thi B : ℚ) : ℝ) with ht | ht
      · have h1 : radial sz u * sx * (-Real.cos ψ) ≤ (B.rh : ℝ) * P.sxh * ((thi B : ℚ) : ℝ) :=
          le_trans b1 (mul_le_mul_of_nonneg_right b2 ht)
        have h2 : α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) ≤
            α ^ 2 * ((B.rh : ℝ) * P.sxh * ((thi B : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : α ^ 2 * ((B.rh : ℝ) * P.sxh * ((thi B : ℚ) : ℝ)) ≤
            (P.alh : ℝ) ^ 2 * ((B.rh : ℝ) * P.sxh * ((thi B : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hαsq
            (mul_nonneg (mul_nonneg hrh (le_trans hsx0 hsx2)) ht)
        exact le_trans h2 (le_trans h3 (le_max_left _ _))
      · have h1 : radial sz u * sx * (-Real.cos ψ) ≤ (B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ) :=
          le_trans b1 (mul_le_mul_of_nonpos_right b2' ht)
        have h2 : α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) ≤
            α ^ 2 * ((B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : α ^ 2 * ((B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ)) ≤
            (P.all : ℝ) ^ 2 * ((B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ)) := by
          have hneg : (B.rl : ℝ) * P.sxl * ((thi B : ℚ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrl0 hsxl) ht
          nlinarith [mul_nonneg (sub_nonneg.2 hαsq') (neg_nonneg.2 hneg)]
        exact le_trans h2 (le_trans h3 (le_max_right _ _))
    nlinarith [a1, a2, a3]
  -- S lower bound
  have hSlo : ((P.Slo B : ℚ) : ℝ) ≤ Sf α sx sz u ψ := by
    unfold Sf GParamsR.Slo
    push_cast
    have htl : ((tlo B : ℚ) : ℝ) ≤ -Real.cos ψ := by
      unfold tlo mm; push_cast; linarith
    have hl0 : (0 : ℝ) ≤ ((P.hl B : ℚ) : ℝ) := by
      unfold GParamsR.hl; push_cast
      exact mul_nonneg (by linarith) (by linarith)
    have hαsq : α ^ 2 ≤ (P.alh : ℝ) ^ 2 := pow_le_pow_left₀ hal.le hα2 2
    have hαsq' : (P.all : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hall0 hα1 2
    have c1 : (P.all : ℝ) ^ 2 * ((B.rl : ℝ) ^ 2 + (P.sxl : ℝ) ^ 2)
        ≤ α ^ 2 * (radial sz u ^ 2 + sx ^ 2) := by
      have e1 : (B.rl : ℝ) ^ 2 ≤ radial sz u ^ 2 := pow_le_pow_left₀ hrl0 hradl 2
      have e2 : (P.sxl : ℝ) ^ 2 ≤ sx ^ 2 := pow_le_pow_left₀ hsxl hsx1 2
      exact mul_le_mul hαsq' (by linarith) (by positivity) (by positivity)
    have c2 : ((P.hl B : ℚ) : ℝ) ^ 2 ≤ hz ^ 2 := pow_le_pow_left₀ hl0 hzlo 2
    have c3 : min ((P.alh : ℝ) ^ 2 * ((B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ)))
          ((P.all : ℝ) ^ 2 * ((B.rl : ℝ) * P.sxl * ((tlo B : ℚ) : ℝ)))
        ≤ α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) := by
      have b1 : radial sz u * sx * ((tlo B : ℚ) : ℝ) ≤ radial sz u * sx * (-Real.cos ψ) :=
        mul_le_mul_of_nonneg_left htl (mul_nonneg hrad0 hsx0)
      have b2 : radial sz u * sx ≤ (B.rh : ℝ) * P.sxh := mul_le_mul hrad hsx2 hsx0 hrh
      have b2' : (B.rl : ℝ) * P.sxl ≤ radial sz u * sx := mul_le_mul hradl hsx1 hsxl hrad0
      rcases le_total 0 ((tlo B : ℚ) : ℝ) with ht | ht
      · have h1 : (B.rl : ℝ) * P.sxl * ((tlo B : ℚ) : ℝ) ≤ radial sz u * sx * (-Real.cos ψ) :=
          le_trans (mul_le_mul_of_nonneg_right b2' ht) b1
        have h2 : (P.all : ℝ) ^ 2 * ((B.rl : ℝ) * P.sxl * ((tlo B : ℚ) : ℝ)) ≤
            α ^ 2 * ((B.rl : ℝ) * P.sxl * ((tlo B : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hαsq' (mul_nonneg (mul_nonneg hrl0 hsxl) ht)
        have h3 : α ^ 2 * ((B.rl : ℝ) * P.sxl * ((tlo B : ℚ) : ℝ)) ≤
            α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        exact le_trans (min_le_right _ _) (le_trans h2 h3)
      · have h1 : (B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ) ≤ radial sz u * sx * (-Real.cos ψ) :=
          le_trans (mul_le_mul_of_nonpos_right b2 ht) b1
        have hneg : (B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hrh (le_trans hsx0 hsx2)) ht
        have h2 : (P.alh : ℝ) ^ 2 * ((B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ)) ≤
            α ^ 2 * ((B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ)) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hαsq) (neg_nonneg.2 hneg)]
        have h3 : α ^ 2 * ((B.rh : ℝ) * P.sxh * ((tlo B : ℚ) : ℝ)) ≤
            α ^ 2 * (radial sz u * sx * (-Real.cos ψ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        exact le_trans (min_le_left _ _) (le_trans h2 h3)
    nlinarith [c1, c2, c3]
  -- conclude
  have h8' : (P.rho : ℝ) ^ 2 * ((P.Shi B : ℚ) : ℝ) ≤ ((P.Nlo B : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast h8
  have h7' : (0 : ℝ) ≤ ((P.Nlo B : ℚ) : ℝ) := by exact_mod_cast h7
  have hrho := F.hrho
  have hroot : (P.rho : ℝ) * √(((P.Shi B : ℚ) : ℝ)) ≤ ((P.Nlo B : ℚ) : ℝ) := by
    by_cases hneg : ((P.Shi B : ℚ) : ℝ) < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le]; simpa using h7'
    · replace hneg := not_lt.1 hneg
      have hsq := Real.sq_sqrt hneg
      have hr0 : 0 ≤ (P.rho : ℝ) * √(((P.Shi B : ℚ) : ℝ)) := mul_nonneg hrho (Real.sqrt_nonneg _)
      have : ((P.rho : ℝ) * √(((P.Shi B : ℚ) : ℝ))) ^ 2 ≤ ((P.Nlo B : ℚ) : ℝ) ^ 2 := by
        rw [mul_pow, hsq]; exact h8'
      exact (pow_le_pow_iff_left₀ hr0 h7' (by norm_num)).1 this
  refine ⟨?_, hSlo, hradl⟩
  unfold BadAt
  intro hbad
  have hsq : √(Sf α sx sz u ψ) ≤ √(((P.Shi B : ℚ) : ℝ)) := Real.sqrt_le_sqrt hS
  nlinarith [mul_le_mul_of_nonneg_left hsq hrho]

end MtlxSpec.LobeError
