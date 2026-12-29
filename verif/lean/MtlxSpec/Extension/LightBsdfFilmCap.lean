import MtlxSpec.Extension.LightBsdfFilmPrepare

/-! EXT-SUPPORT: EXT-004 — lb_stack_cap in substrate-to-air order.
All layer indices are positive. The exterior interface uses n ≥ 1. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

noncomputable def combine (a b : ℝ) := (a+b)/(1+a*b)

theorem combine_unit {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : combine a b ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  unfold combine
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

/-- The bound on the substrate-to-current index ratio telescopes through
every interface, even when indices alternate up and down. -/
theorem combine_invariant {n m a base : ℝ} (hn : 0 < n) (hm : 0 < m)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (h : base*(1-a) ≤ n*(1+a)) :
    let z := combine a |amp n m|
    z ∈ Set.Icc (0:ℝ) 1 ∧ base*(1-z) ≤ m*(1+z) := by
  have hb : |amp n m| ∈ Set.Icc (0:ℝ) 1 :=
    ⟨abs_nonneg _, by rw [abs_le]; constructor <;> nlinarith [amp_strict hn hm]⟩
  refine ⟨combine_unit ha hb, ?_⟩
  have hi : n*(1-|amp n m|) ≤ m*(1+|amp n m|) := by
    have hh := mul_le_mul_of_nonneg_right (le_abs_self (amp n m)) (add_pos hn hm).le
    rw [show amp n m * (n+m) = n-m from div_mul_cancel₀ _ (add_pos hn hm).ne'] at hh
    linarith
  have step : base*(1-a)*(1-|amp n m|) ≤ m*(1+|amp n m|)*(1+a) := (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hb.2)).trans
    (by
      rw [mul_right_comm n]
      exact mul_le_mul_of_nonneg_right hi (by linarith [ha.1] : 0 ≤ 1+a))
  have hp : 0 < 1+a*|amp n m| := by have := ha.1; positivity
  dsimp only [combine]
  field_simp
  linarith

noncomputable def capWalk (a n : ℝ) : List ℝ → ℝ
  | [] => a
  | m::ms => capWalk (combine a |amp n m|) m ms

theorem capWalk_bounds {a n base : ℝ} (hn : 0 < n) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : base*(1-a) ≤ n*(1+a)) (ms : List ℝ) (hs : ∀ m ∈ ms, 0 < m) :
    let z := capWalk a n (ms ++ [1])
    z ∈ Set.Icc (0:ℝ) 1 ∧ base*(1-z) ≤ 1+z := by
  induction ms generalizing a n with
  | nil => simpa [capWalk] using combine_invariant hn zero_lt_one ha h
  | cons m ms ih =>
    have hm := hs m (by simp)
    obtain ⟨hz,hi⟩ := combine_invariant hn hm ha h
    exact ih hm hz hi (fun x hx => hs x (by simp [hx]))

noncomputable def stackReserve (r : ℝ) (ms : List ℝ) :=
  let a := capWalk 0 (indexOfF0 r) (ms ++ [1])
  a*a + margin r * (1-a*a)

theorem stackReserve_bounds {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ms : List ℝ) (hs : ∀ m ∈ ms, 0 < m) :
    r ≤ stackReserve r ms ∧ stackReserve r ms ≤ 1 := by
  have ht : 0 < 1-Real.sqrt r := by nlinarith [Real.sq_sqrt hr]
  have hn : 0 < indexOfF0 r := by unfold indexOfF0; positivity
  obtain ⟨⟨ha,hb⟩,hi⟩ := capWalk_bounds (a := 0) (base := indexOfF0 r) hn
    ⟨le_rfl,zero_le_one⟩ (by simp) ms hs
  set z := capWalk 0 (indexOfF0 r) (ms ++ [1])
  change (1+Real.sqrt r)/(1-Real.sqrt r)*(1-z) ≤ 1+z at hi
  field_simp at hi
  have hl : Real.sqrt r ≤ z := by linarith
  have he : r ≤ z*z := by nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg r]
  have hh : 0 ≤ 1-z*z := by nlinarith
  have hm : 0 ≤ margin r ∧ margin r ≤ 1 := by
    unfold margin
    cases max_choice (0:ℝ) (1-25*r) <;> constructor <;> linarith [le_max_left (0:ℝ) (1-25*r)]
  change r ≤ z*z + margin r * (1-z*z) ∧ _ ≤ _
  unfold stackReserve
  constructor
  · linarith [mul_nonneg hm.1 hh]
  · change z*z + margin r * (1-z*z) ≤ 1
    linarith [mul_le_of_le_one_left hh hm.2]

theorem stack_highlight_bound (r w c film : ℝ) (hw : 0 ≤ w) (ms : List ℝ) :
    blend w (highlight r c) (min film (highlight (stackReserve r ms) c)) ≤
      highlight (r+w*(stackReserve r ms-r)) c := by
  unfold blend
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hw)).trans_eq ?_
  unfold highlight
  ring

def combine32 (a b : B) := (a.add b).divide ((point 1).add (a.mul b))

def capWalk32 (a n : B) : List B → B
  | [] => a
  | m::ms => capWalk32 (combine32 a (amp32 n m).mag) m ms

def capChecks (a n : B) : List B → Bool
  | [] => true
  | m::ms =>
    let b := (amp32 n m).mag
    decide ((n.add m).v ≠ 0) && decide (((point 1).add (a.mul b)).e <
      ((point 1).add (a.mul b)).v) && capChecks (combine32 a b) m ms

theorem capWalk32_ok {xs : List B} {ms : List ℝ}
    (hl : List.Forall₂ (fun b m => b.covers m ∧ 0 < m) xs ms)
    {a n : B} {A N : ℝ} (ha : a.covers A) (hn : n.covers N) (pn : 0 < N)
    (h : capChecks a n xs = true) :
    (capWalk32 a n xs).covers (capWalk A N ms) := by
  induction hl generalizing a n A N with
  | nil => exact ha
  | cons hm _ ih =>
    simp only [capChecks, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb := (amp32_covers hn hm.1 pn hm.2 h.1.1).mag
    exact ih ((ha.add hb).divide (one.add (ha.mul hb)) h.1.2) hm.1 hm.2 h.2

def substrate32 (f : B) :=
  let t := root32 f
  ((point 1).add t).divide ((point 1).sub t)

/-- SPEC: LightRT lightbsdf.h lb_stack_cap. The list starts at the
substrate. The exterior magnitude agrees with the signed C expression
when the outermost prepared index is at least one. -/
def stackCap32 (f : B) (xs : List B) :=
  let a := capWalk32 (point 0) (substrate32 f) (xs ++ [point 1])
  let low := (point 0).upper ((point 1).sub ((point 25).mul f))
  let m := (rnd (1/50) 0).add ((point (1/8)).mul low)
  let e := a.mul a
  clip (e.add (m.mul ((point 1).sub e)))

private theorem withAir {xs : List B} {ms : List ℝ}
    (h : List.Forall₂ (fun b m => b.covers m ∧ 0 < m) xs ms) :
    List.Forall₂ (fun b m => b.covers m ∧ 0 < m) (xs ++ [point 1]) (ms ++ [1]) := by
  induction h with
  | nil => exact .cons ⟨one,zero_lt_one⟩ .nil
  | cons h _ ih => exact .cons h ih

theorem stackCap32_ok {f : B} {r : ℝ} (hf : f.covers r) (hr : 0 ≤ r) (hu : r < 1)
    (finite : Binary32.exponent (Binary32.roundRat f.v).bits < 255)
    (sign : Binary32.sign (Binary32.roundRat f.v).bits = false)
    (pos : positive ((point 1).sub (root32 f)))
    {xs : List B} {ms : List ℝ}
    (hl : List.Forall₂ (fun b m => b.covers m ∧ 0 < m) xs ms)
    (hs : ∀ m ∈ ms, 0 < m)
    (check : capChecks (point 0) (substrate32 f) (xs ++ [point 1]) = true) :
    (stackCap32 f xs).covers (stackReserve r ms) := by
  have ht := root32_covers hf hr finite sign
  have hi : (substrate32 f).covers (indexOfF0 r) := (one.add ht).divide (one.sub ht) pos
  have hp : 0 < 1-Real.sqrt r := by nlinarith [Real.sq_sqrt hr]
  have hn : 0 < indexOfF0 r := by unfold indexOfF0; positivity
  have hz : (point 0).covers 0 := by simp [point,B.covers]
  have ha := capWalk32_ok (withAir hl) hz hi hn check
  have hc : (rnd (1/50) 0).covers (1/50) := by apply rnd_covers; norm_num
  have low := hz.upper (one.sub ((show (point 25).covers 25 by simpa using point_covers 25).mul hf))
  have hm := hc.add ((show (point (1/8)).covers (1/8) by simpa using point_covers (1/8)).mul low)
  rw [show (1:ℝ)/50 + 1/8 * max 0 (1-25*r) = margin r by unfold margin; ring] at hm
  have he := ha.mul ha
  obtain ⟨h1,h2⟩ := stackReserve_bounds hr hu ms hs
  exact clip_covers (he.add (hm.mul (one.sub he))) ⟨hr.trans h1,h2⟩

/- LightRT input order [2, 1.5], over a 4 percent bare substrate. -/
set_option maxHeartbeats 5000000 in
theorem cap_example :
    let f := rnd (1/25) 0
    let layers := [point (3/2),point 2]
    capChecks (point 0) (substrate32 f) (layers ++ [point 1]) = true ∧
    (stackCap32 f layers).v = 14930337/67108864 ∧
    (stackCap32 f layers).e ≤ 1/100000 := by
  decide +kernel

open MtlxSpec.Certified MtlxSpec.Transport MtlxSpec.LightBsdf

/-- SPEC: LightRT lightbsdf.h lb_spec_f0. The input weight is already clamped. -/
def stackBudget32 (f w cap : B) := f.add (w.mul (cap.sub f))

/-- The actual clipped Schlick response funds the lower layer for any
measurable nonnegative film power. The error allowance accounts for the
rounded budget and remaining throughput, not angular sampling error. -/
theorem stack_energy (cert : ReflBoundCertificates) (α μ : ℚ)
    (hμ : 0 < (μ:ℝ)) (hμ1 : (μ:ℝ) ≤ 1)
    {r w : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (ms : List ℝ) (hs : ∀ m ∈ ms, 0 < m)
    (F : ℝ → ℝ) (hF : Measurable F) (hpos : ∀ c ∈ Set.Icc (0:ℝ) 1, 0 ≤ F c)
    {f weight cap : B} (hf : f.covers r) (hw' : weight.covers w)
    (hc : cap.covers (stackReserve r ms)) {base : ℝ} (hb : base ≤ 1) :
    let b := stackBudget32 f weight cap
    filmAlbedo μ α (fun c => blend w (highlight r c)
      (min (F c) (highlight (stackReserve r ms) c))) +
      (through32 α μ b.v : ℝ)*base ≤ 1 + (energyError α μ b : ℝ) := by
  obtain ⟨hl,hu⟩ := stackReserve_bounds hr hr1 ms hs
  have h0 := hr.trans hl
  have hbudget : r+w*(stackReserve r ms-r) ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> nlinarith [hw.1,hw.2]
  refine film_energy32 α μ (hf.add (hw'.mul (hc.sub hf))) ?_ hb
  refine le_trans (filmAlbedo_le hμ hμ1 hbudget _ ?_ ?_)
    (reflAlbedo_le_albedoUpper cert μ α _ hμ hμ1 hbudget.1 hbudget.2)
  · unfold blend highlight
    fun_prop
  intro c h
  have hz := highlight_unit (r := stackReserve r ms) ⟨h0,hu⟩ h
  exact ⟨(blend_unit hw (highlight_unit ⟨hr,hr1.le⟩ h)
    ⟨le_min (hpos c h) hz.1, (min_le_right _ _).trans hz.2⟩).1,
    stack_highlight_bound _ _ _ _ hw.1 ms⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
