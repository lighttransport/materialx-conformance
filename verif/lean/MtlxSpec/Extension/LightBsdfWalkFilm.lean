import MtlxSpec.Extension.LightBsdfFilm
import MtlxSpec.Extension.LightBsdfWalkEnergy

/-! EXT-SUPPORT: EXT-003 — the walk with a thin film at its interface.

`Surf.film` is the walk's surface with `lb_iface`'s reflectance, so the theorems about `lb_walk` hold
with a film: it samples a reciprocal BSDF (`walk_reciprocal`), and that BSDF keeps all the energy
(`bsdf_albedo_one`). They inherit those theorems' assumptions; in particular one wavelength per path,
exact arithmetic, no bounce cap, and different indices on the two sides (so not the thin wall of a
soap bubble, which does not walk). -/

namespace MtlxSpec.LightBsdf.WalkDielectric

open MtlxSpec.LightBsdf.Walk
open MtlxSpec.Extension.LightBsdfFilm

/-- The film's reflectance from either side, at any real cosine. -/
private noncomputable def filmCoin (n : Bool → ℝ) (w nf d nm : ℝ) (s : Bool) (c : ℝ) : ℝ :=
  if 1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2) ≤ 0 then 1 else
    max 0 (min (iface w (n s / n (!s)) (max c 0) nf d nm) 1)

private theorem measurable_airy {r s t : ℝ → ℝ} (hr : Measurable r) (hs : Measurable s)
    (ht : Measurable t) : Measurable fun c => airy (r c) (s c) (t c) := by
  unfold airy
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const (by fun_prop)

private theorem measurable_amp {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun c => amp (u c) (v c) := by
  unfold amp; fun_prop

private theorem measurable_iface (w η nf d nm : ℝ) : Measurable fun c => iface w η (max c 0) nf d nm := by
  have hc : Measurable fun c : ℝ => max c 0 := measurable_id.max measurable_const
  have h2 : Measurable fun c : ℝ => k2 η (max c 0) nf := by unfold k2; fun_prop
  have h3 : Measurable fun c : ℝ => k3 η (max c 0) := by unfold k3; fun_prop
  have s2 := h2.sqrt
  have s3 := h3.sqrt
  have hF : Measurable fun c : ℝ => lbFresnel η (max c 0) := by
    unfold lbFresnel
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const (by fun_prop)
  have hs : Measurable fun c : ℝ =>
      Real.sin (2 * Real.pi * (nf * d * Real.sqrt (k2 η (max c 0) nf) / nm)) ^ 2 := by fun_prop
  have hR : Measurable fun c : ℝ => filmR η (max c 0) nf d nm := by
    unfold filmR
    refine Measurable.ite ((measurableSet_le h2 measurable_const).union
      (measurableSet_le h3 measurable_const)) measurable_const ?_
    exact ((measurable_airy (measurable_amp (measurable_const.mul hc) (measurable_const.mul s2))
        (measurable_amp (measurable_const.mul s2) (measurable_const.mul s3)) hs).add
      (measurable_airy (measurable_amp (measurable_const.mul hc) (measurable_const.mul s2))
        (measurable_amp (measurable_const.mul s2) (measurable_const.mul s3)) hs)).div_const 2
  unfold iface
  exact hF.add (measurable_const.mul (hR.sub hF))

/-- A film of index `nf` and thickness `d` with weight `w`, at the wavelength `nm`. -/
noncomputable def Surf.film (a : ℝ) (n : Bool → ℝ) (ha : 0 < a) (hn : ∀ s, 0 < n s)
    (hne : n true ≠ n false) (w nf d nm : ℝ) : Surf where
  a := a
  n := n
  R := filmCoin n w nf d nm
  ha := ha
  hn := hn
  hne := hne
  R_nonneg s c := by
    unfold filmCoin; split_ifs
    · exact zero_le_one
    · exact le_max_left _ _
  R_le s c := by
    unfold filmCoin; split_ifs
    · exact le_rfl
    · exact max_le zero_le_one (min_le_right _ _)
  R_meas s := by
    unfold filmCoin
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      (measurable_const.max ((measurable_iface _ _ _ _ _).min measurable_const))
  R_tir s c h := ite_eq_left h
  R_recip s c hc hk := by
    have hη : 0 < n s / n (!s) := div_pos (hn _) (hn _)
    have e : n (!s) / n (!!s) = 1 / (n s / n (!s)) := by rw [Bool.not_not, one_div_div]
    have hct := Real.sqrt_pos.mpr hk
    have back : 1 - (1 / (n s / n (!s))) ^ 2 *
        (1 - Real.sqrt (1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2)) ^ 2) = c ^ 2 := by
      rw [Real.sq_sqrt hk.le]; field_simp [(hn s).ne', (hn (!s)).ne']; ring
    have swap : iface w (1 / (n s / n (!s))) (Real.sqrt (1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2)))
        nf d nm = iface w (n s / n (!s)) c nf d nm := by
      have f := filmR_swap (η := n s / n (!s)) (c := c) nf d nm hη hc hk
      unfold k3 at f
      unfold iface
      rw [f, MtlxSpec.LightBsdf.Transmit.lbFresnel_reciprocal hη hc hk]
    unfold filmCoin
    rw [e, back, ite_eq_right (not_le.mpr (pow_pos hc 2)), ite_eq_right (not_le.mpr hk),
      max_eq_left hct.le, max_eq_left hc.le, swap]

/-- At the cosines the walk uses, the coin's probability is `lb_iface` itself. -/
theorem Surf.film_R {a : ℝ} {n : Bool → ℝ} (ha : 0 < a) (hn : ∀ s, 0 < n s) (hne : n true ≠ n false)
    {w nf d nm c : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hnf : 0 ≤ nf) (hc : 0 ≤ c) (s : Bool) :
    (Surf.film a n ha hn hne w nf d nm).R s c = iface w (n s / n (!s)) c nf d nm := by
  have hη : 0 ≤ n s / n (!s) := (div_pos (hn _) (hn _)).le
  show filmCoin n w nf d nm s c = _
  unfold filmCoin
  split_ifs with h
  · unfold iface lbFresnel filmR
    rw [ite_eq_left h, ite_eq_left (Or.inr (show k3 (n s / n (!s)) c ≤ 0 from h))]
    ring
  · have m := iface_mem d nm hw hw1 hη hc hnf
    rw [max_eq_left hc, min_eq_left m.2, max_eq_right m.1]

/-- SPEC: MaterialX.PBRSpec.md L394-403. The statements are not empty: a film on glass in air. -/
noncomputable example : Surf := Surf.film (1 / 2) (fun s => if s then 1 else 3 / 2) (by norm_num)
  (fun s => by split_ifs <;> norm_num) (by norm_num) 1 (7 / 5) 450 550

end MtlxSpec.LightBsdf.WalkDielectric
