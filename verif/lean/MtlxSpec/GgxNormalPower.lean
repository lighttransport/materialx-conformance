import MtlxSpec.IntervalExpr
import MtlxSpec.DielectricEnergy

/-!
# Normal-view GGX joint-power integrand
SPEC: MaterialX.PBRSpec.md L319-330, L572-590, L1111-1165
This is the LightRT power convention with eta=incident/transmitted IOR. The
normal-view GGX radial CDF variable is u=t², with measure 2t dt. Angular/CDF
transport adapters are separate from the pointwise power and interval proofs.
-/
namespace MtlxSpec
open Real
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

noncomputable def interfacePower (a b : ℝ) : ℝ := ((a-b)/(a+b))^2

theorem interfacePower_range (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ interfacePower a b ∧ interfacePower a b ≤ 1 := by
  refine ⟨sq_nonneg _,?_⟩
  by_cases h : a+b=0
  · simp [interfacePower,h]
  · have hd : 0 < a+b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    unfold interfacePower
    rw [div_pow,div_le_one (sq_pos_of_pos hd)]
    nlinarith [mul_nonneg ha hb]

/-- SPEC: MaterialX.PBRSpec.md L572-590. Native incident/transmitted-IOR
Fresnel power, with TIR including the critical boundary. -/
noncomputable def nativeDielectricPowerFresnel (eta cosine : ℝ) : ℝ :=
  if 1-eta^2*(1-cosine^2) ≤ 0 then 1 else
    let transmitted := Real.sqrt (1-eta^2*(1-cosine^2))
    (interfacePower (eta*cosine) transmitted+interfacePower cosine (eta*transmitted))/2

theorem nativeDielectricPowerFresnel_range (eta cosine : ℝ) (he : 0 ≤ eta) (hc : 0 ≤ cosine) :
    0 ≤ nativeDielectricPowerFresnel eta cosine ∧ nativeDielectricPowerFresnel eta cosine ≤ 1 := by
  unfold nativeDielectricPowerFresnel
  split_ifs with h
  · norm_num
  · have hs := Real.sqrt_nonneg (1-eta^2*(1-cosine^2))
    have h1 := interfacePower_range (eta*cosine) _ (mul_nonneg he hc) hs
    have h2 := interfacePower_range cosine _ hc (mul_nonneg he hs)
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem lightRtGgxSmithG1_range (alpha cosine : ℝ) (hc1 : cosine ≤ 1) :
    0 ≤ lightRtGgxSmithG1 alpha cosine ∧ lightRtGgxSmithG1 alpha cosine ≤ 1 := by
  unfold lightRtGgxSmithG1
  split_ifs with hc
  · norm_num
  · have hp : 0 < cosine := lt_of_not_ge hc
    have hr : cosine ≤ Real.sqrt (alpha^2+(1-alpha^2)*cosine^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg (sq_nonneg alpha) (show 0 ≤ 1-cosine^2 by nlinarith)]
    have hd : 0 < cosine+Real.sqrt (alpha^2+(1-alpha^2)*cosine^2) := by linarith
    exact ⟨div_nonneg (by positivity) hd.le,(div_le_one hd).2 (by linarith)⟩

/-- SPEC: MaterialX.PBRSpec.md L319-330. Half-vector cosine in the normal-view
GGX radial-CDF coordinate t=sqrt(u). -/
noncomputable def normalGgxHalfCos (alpha t : ℝ) : ℝ :=
  t/Real.sqrt (alpha^2+(1-alpha^2)*t^2)

theorem normalGgxHalfCos_range (alpha t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1) : 0 ≤ normalGgxHalfCos alpha t ∧ normalGgxHalfCos alpha t ≤ 1 := by
  have hα : 0 ≤ 1-alpha^2 := by nlinarith
  have hd : 0 < Real.sqrt (alpha^2+(1-alpha^2)*t^2) := Real.sqrt_pos.mpr (by positivity)
  have hs : t ≤ Real.sqrt (alpha^2+(1-alpha^2)*t^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg alpha) (show 0 ≤ 1-t^2 by nlinarith [ht.1,ht.2])]
  exact ⟨div_nonneg ht.1 hd.le,(div_le_one hd).2 hs⟩

/-- Snell's transmitted normal cosine for a normal view and an accepted
microfacet. eta is incident/transmitted IOR. -/
noncomputable def normalSnellCos (eta cosine : ℝ) : ℝ :=
  eta*(1-cosine^2)+cosine*Real.sqrt (1-eta^2*(1-cosine^2))

theorem normalSnellCos_range (eta cosine : ℝ) (he : 0 ≤ eta)
    (hc : 0 ≤ cosine ∧ cosine ≤ 1) (htrans : 0 ≤ 1-eta^2*(1-cosine^2)) :
    0 ≤ normalSnellCos eta cosine ∧ normalSnellCos eta cosine ≤ 1 := by
  have hsin : 0 ≤ 1-cosine^2 := by nlinarith [hc.1,hc.2]
  have hs0 := Real.sqrt_nonneg (1-eta^2*(1-cosine^2))
  have hs2 := Real.sq_sqrt htrans
  have hn : 0 ≤ normalSnellCos eta cosine := by
    unfold normalSnellCos
    exact add_nonneg (mul_nonneg he hsin) (mul_nonneg hc.1 hs0)
  have hid : (normalSnellCos eta cosine)^2+
      (1-cosine^2)*(eta*cosine-Real.sqrt (1-eta^2*(1-cosine^2)))^2=1 := by
    calc _ = eta^2*(1-cosine^2)+(Real.sqrt (1-eta^2*(1-cosine^2)))^2 := by
           unfold normalSnellCos
           ring
         _ = 1 := by rw [hs2]; ring
  have hp := mul_nonneg hsin (sq_nonneg (eta*cosine-Real.sqrt (1-eta^2*(1-cosine^2))))
  exact ⟨hn,by nlinarith⟩

/-- Native normal-view joint single-scatter power under the microfacet proposal;
Smith rejection and Fresnel partition are shared by reflection/transmission. -/
noncomputable def normalGgxJointPower (alpha eta t : ℝ) : ℝ :=
  let c := normalGgxHalfCos alpha t
  let f := nativeDielectricPowerFresnel eta c
  let mr := lightRtGgxSmithG1 alpha (2*c^2-1)
  let mt := if 1-eta^2*(1-c^2) ≤ 0 then 0 else lightRtGgxSmithG1 alpha (normalSnellCos eta c)
  f*mr+(1-f)*mt

theorem normalGgxJointPower_range (alpha eta t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 ≤ eta) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ normalGgxJointPower alpha eta t ∧ normalGgxJointPower alpha eta t ≤ 1 := by
  obtain ⟨hc,hc1⟩ := normalGgxHalfCos_range alpha t ha ha1 ht
  have hf := nativeDielectricPowerFresnel_range eta _ he hc
  have hr := lightRtGgxSmithG1_range alpha (2*(normalGgxHalfCos alpha t)^2-1) (by nlinarith)
  have hmt : 0 ≤ (if 1-eta^2*(1-(normalGgxHalfCos alpha t)^2) ≤ 0 then 0 else
      lightRtGgxSmithG1 alpha (normalSnellCos eta (normalGgxHalfCos alpha t))) ∧
      (if 1-eta^2*(1-(normalGgxHalfCos alpha t)^2) ≤ 0 then 0 else
      lightRtGgxSmithG1 alpha (normalSnellCos eta (normalGgxHalfCos alpha t))) ≤ 1 := by
    split_ifs with h
    · norm_num
    · exact lightRtGgxSmithG1_range alpha _ (normalSnellCos_range eta _ he ⟨hc,hc1⟩ (le_of_lt (lt_of_not_ge h))).2
  have h := dielectric_fraction_budget _ _ _ hf hr hmt
  exact ⟨add_nonneg h.1 h.2.1,h.2.2⟩

/-- The normal-view t-density is bounded by 2t, giving a rigorous fallback
bound on unresolved integration cells. -/
noncomputable def normalGgxJointDensity (alpha eta t : ℝ) : ℝ := 2*t*normalGgxJointPower alpha eta t

theorem normalGgxJointDensity_range (alpha eta t : ℝ) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (he : 0 ≤ eta) (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ normalGgxJointDensity alpha eta t ∧ normalGgxJointDensity alpha eta t ≤ 2*t := by
  have h := normalGgxJointPower_range alpha eta t ha ha1 he ht
  exact ⟨mul_nonneg (by linarith [ht.1]) h.1,
    by simpa [normalGgxJointDensity] using mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 2*t by linarith [ht.1])⟩

end MtlxSpec
