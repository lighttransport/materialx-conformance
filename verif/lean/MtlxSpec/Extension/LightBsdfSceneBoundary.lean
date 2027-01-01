import MtlxSpec.Extension.LightBsdfSceneCDF
import MtlxSpec.Extension.LightBsdfCameraInputs

/-! EXT-SUPPORT: EXT-004 — packed scene, shadow resolution and paired image errors. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT spectral.glsl SpectralScene binding 12. Values are
the numerical values of the uploaded float words. -/
def sceneWords (cdf light : ℕ → ℚ) (flag : ℚ) (k : ℕ) :=
  if k ≤ 400 then cdf k else if k < 801 then light (k-401) else flag

/-- SPEC: LightRT spectral.glsl vksp_illum. The fallback table contains
the D65 values at the cell midpoints. -/
def sceneLight (words d65 : ℕ → ℚ) (nm : ℚ) :=
  let i := min 399 ⌊nm-380⌋₊
  if words 801 > 1/2 then words (401+i) else d65 i

theorem scene_decode (cdf light d65 : ℕ → ℚ) (flag t : ℚ) (i : ℕ)
    (hi : i < 400) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let w := sceneWords cdf light flag
    w i = cdf i ∧ w (i+1) = cdf (i+1) ∧
    sceneLight w d65 (cellClamp i t) = if flag > 1/2 then light i else d65 i := by
  obtain ⟨a,b⟩ := cellClamp_ok i t hi ht hu
  have hf : ⌊cellClamp i t-380⌋₊ = i :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith,by linarith⟩
  simp [sceneLight,hf,min_eq_right (show i ≤ 399 by omega),sceneWords,
    show i ≤ 400 by omega,show i+1 ≤ 400 by omega,show 401+i < 801 by omega,
    show ¬401+i ≤ 400 by omega]

/-- SPEC: LightRT spt_kernel.h spt_k_resolve. A valid unblocked
shadow deposits one lane into XYZ and the corresponding band. -/
def shadow (mode : DeviceMode) (xyz band l cmf : B) (valid blocked : ℕ) :=
  if valid ≠ 0 ∧ blocked = 0 then deposit mode xyz band l cmf else (xyz,band)

/-- SPEC: LightRT spt_kernel.h spt_k_resolve. Charge the difference
between the reference branch and the actual branch to each radius. -/
def shadowBound (mode : DeviceMode) (xyz band l cmf : B)
    (valid blocked actualValid actualBlocked : ℕ) :=
  let a := shadow mode xyz band l cmf valid blocked
  let b := shadow mode xyz band l cmf actualValid actualBlocked
  (observed a.1 b.1.v, observed a.2 b.2.v)

theorem shadow_ok (mode : DeviceMode) {xyz band l cmf : B} {X S L C : ℝ}
    (hx : xyz.covers X) (hs : band.covers S) (hl : l.covers L) (hc : cmf.covers C)
    (valid blocked actualValid actualBlocked : ℕ) :
    let a := shadowBound mode xyz band l cmf valid blocked actualValid actualBlocked
    let r := if valid ≠ 0 ∧ blocked = 0 then max 0 L else 0
    a.1.covers (r*C*100+X) ∧ a.2.covers (S+r*100/5) := by
  dsimp only [shadowBound]
  constructor
  · apply observed_ok
    unfold shadow
    split
    · exact (deposit_ok hx hs hl hc mode).1
    · simpa using hx
  · apply observed_ok
    unfold shadow
    split
    · exact (deposit_ok hx hs hl hc mode).2
    · simpa using hs

-- A translated program may be checked on an individual launch by
-- comparing its readback with the modeled center at a fixed tolerance.
theorem readback_ok {a : B} {x : ℝ} (ha : a.covers x) (device tolerance : ℚ)
    (h : |device-a.v| ≤ tolerance) :
    (B.mk device (a.e+tolerance)).covers x := by
  have hh := observed_ok ha device
  unfold B.covers observed at *
  dsimp at *
  exact hh.trans (by exact_mod_cast add_le_add_right h a.e)

/-- SPEC: LightRT spectral_pt/main.c sample means. Each row is a
paired image component over a finite set of equally likely runs. -/
def exceedances {n : ℕ} (delta : Fin n → ℚ) (threshold : ℚ) :=
  (univ.filter fun i => threshold ≤ |delta i|).card

theorem paired_tail {n : ℕ} (delta : Fin n → ℚ) (threshold : ℚ)
    (ht : 0 < threshold) :
    (exceedances delta threshold : ℚ) ≤ (∑ i, delta i ^ 2) / threshold ^ 2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  unfold exceedances
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (g := fun i => delta i ^ 2) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  intro i hi
  simpa using pow_le_pow_left₀ ht.le (mem_filter.mp hi).2 2

/-- SPEC: LightRT spt_kernel.h SptRay. A hit well inside the
segment blocks it under either endpoint convention. -/
def occlusion {n : ℕ} (lo hi : ℚ) (hit : Fin n → ℚ) : Bool :=
  decide (∃ i, lo < hit i ∧ hit i < hi)

/-- SPEC: LightRT spt_kernel.h SptRay. Compare each interval with
both ray endpoints, excluding uncertain and grazing decisions. -/
def separated (lo hi hit : B) : Bool :=
  decide (hit.v+hit.e < lo.v-lo.e ∨ hi.v+hi.e < hit.v-hit.e ∨
    (lo.v+lo.e < hit.v-hit.e ∧ hit.v+hit.e < hi.v-hi.e))

theorem stable_occlusion {n : ℕ} (lo hi : B) (hit : Fin n → B)
    (a b : ℚ) (t : Fin n → ℚ)
    (ha : |lo.v-a| ≤ lo.e) (hb : |hi.v-b| ≤ hi.e)
    (ht : ∀ i, |(hit i).v-t i| ≤ (hit i).e)
    (hs : ∀ i, separated lo hi (hit i)) :
    occlusion lo.v hi.v (fun i => (hit i).v) = occlusion a b t := by
  have same (i : Fin n) :
      (lo.v < (hit i).v ∧ (hit i).v < hi.v) ↔ (a < t i ∧ t i < b) := by
    have h := hs i
    simp only [separated,decide_eq_true_eq] at h
    obtain ⟨l,r⟩ := abs_le.mp (ht i)
    obtain ⟨u,v⟩ := abs_le.mp ha
    obtain ⟨w,z⟩ := abs_le.mp hb
    rcases h with h|h|⟨h,k⟩ <;> constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [occlusion,same]

-- Summing over a finite run population allows arbitrary dependence
-- between the two renderers in a pair. Distinct samples must have zero
-- cross moment for this inverse-sample-count bound.
theorem paired_mean_tail {runs samples : ℕ} (d : Fin samples → Fin runs → ℚ)
    (threshold budget : ℚ) (ht : 0 < threshold) (hn : 0 < samples)
    (cross : ∀ i j, i ≠ j → ∑ r, d i r * d j r = 0)
    (moment : ∀ i, ∑ r, d i r ^ 2 ≤ budget) :
    (exceedances (fun r => (∑ i, d i r)/samples) threshold : ℚ) ≤
      budget / samples / threshold ^ 2 := by
  have diag (i : Fin samples) : ∑ j, ∑ r, d i r * d j r ≤ budget := by
    rw [sum_eq_single i]
    · simpa [sq] using moment i
    · exact fun j _ hj => cross i j hj.symm
    · simp
  have h : ∑ r, (∑ i, d i r)^2 ≤ samples * budget := by
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    refine le_trans (b := ∑ _i : Fin samples, budget) (sum_le_sum ?_) ?_
    · intro i _
      rw [sum_comm]
      exact diag i
    · simp
  refine (paired_tail _ threshold ht).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  simp only [div_pow,← sum_div]
  have hp : 0 < (samples:ℚ) := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) hp).mpr
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]

end MtlxSpec.Extension.LightBsdfFilm.F32
