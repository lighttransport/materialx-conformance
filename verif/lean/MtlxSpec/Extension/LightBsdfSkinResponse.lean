import MtlxSpec.Extension.LightBsdfSkinAngular
import MtlxSpec.Extension.LightBsdfBounds

/-!
EXT-SUPPORT: EXT-004. The roughness and optical-state dependent skin profile.
The regression weights below enter after interpolation and clamping. The MC
fit and the physical accuracy of the optical data are empirical inputs.
-/

namespace MtlxSpec.LightBsdfSkinResponse

/-- SPEC: EXT-004 skin, skin.h lbs_skin_coef. -/
def coefficient (lo hi t : ℚ) : ℚ := min (7/2) (max (1/100) (lo + t * (hi-lo)))

theorem coefficient_mem (lo hi t : ℚ) : coefficient lo hi t ∈ Set.Icc (1/100 : ℚ) (7/2) :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- SPEC: EXT-004 skin, cosine average of the raw polynomial. -/
def normalizer (b c g : ℚ) : ℚ := 5/6 + b/10 + c*(17/330) + g/66

/-- SPEC: EXT-004 skin, skin.h lbs_skin_basis. -/
def profile (b c g μ : ℚ) : ℚ :=
  let x := 1 - μ
  ((1 - x^2) + b * (x^2 - x^4) + c * (x^4 - x^10) + g * x^10) / normalizer b c g

theorem profile_nonneg {b c g μ : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hμ : μ ∈ Set.Icc (0 : ℚ) 1) : 0 ≤ profile b c g μ := by
  have h0 : 0 ≤ 1 - μ := sub_nonneg.mpr hμ.2
  have h1 : 1 - μ ≤ 1 := sub_le_self _ hμ.1
  have h2 := pow_le_one₀ h0 h1 (n := 2)
  have h4 : (1 - μ)^4 ≤ (1 - μ)^2 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h10 : (1 - μ)^10 ≤ (1 - μ)^4 := pow_le_pow_of_le_one h0 h1 (by decide)
  unfold profile normalizer
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (sub_nonneg.mpr h2)
    (mul_nonneg hb (sub_nonneg.mpr h4))) (mul_nonneg hc (sub_nonneg.mpr h10)))
    (mul_nonneg hg (pow_nonneg h0 _))) (by positivity)

/-- SPEC: EXT-004 skin, normalized directional kernel times π before mixing. -/
def kernel (b c g ρ Ti To Tn μi μo : ℚ) : ℚ :=
  min (min Ti To) (Tn * ρ * (profile b c g μi * profile b c g μo))

theorem swap (b c g ρ Ti To Tn μi μo : ℚ) :
    kernel b c g ρ Ti To Tn μi μo = kernel b c g ρ To Ti Tn μo μi := by
  unfold kernel
  rw [min_comm Ti To, mul_comm (profile b c g μi)]

theorem budget {b c g ρ Ti To Tn μi μo : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hr : 0 ≤ ρ) (hi : 0 ≤ Ti) (ho : 0 ≤ To) (hn : 0 ≤ Tn)
    (i : μi ∈ Set.Icc (0 : ℚ) 1) (o : μo ∈ Set.Icc (0 : ℚ) 1) :
    kernel b c g ρ Ti To Tn μi μo ∈ Set.Icc 0 (min Ti To) :=
  ⟨le_min (le_min hi ho) (mul_nonneg (mul_nonneg hn hr)
    (mul_nonneg (profile_nonneg hb hc hg i) (profile_nonneg hb hc hg o))), min_le_left _ _⟩

/-- SPEC: EXT-004 skin, skin_tables / skin_response.json normal_gain: the NIST calibration
constant C = 1.0350206 over the IOR 1.4 normal pass 0.9556944, rounded to six digits. -/
def normalGain : ℚ := 1083004/1000000

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile (normal anchoring). The profile product times
the normalizer and the normal gain: the shape is unchanged, the value at normal is fixed. -/
def anchored (b c g μi μo : ℚ) : ℚ :=
  profile b c g μi * profile b c g μo * (normalizer b c g * normalGain)

theorem normalizer_pos {b c g : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g) :
    0 < normalizer b c g := by unfold normalizer; positivity

/-- At normal incidence the basis is the reciprocal of its normalizer. -/
theorem profile_one (b c g : ℚ) :
    profile b c g 1 = 1 / normalizer b c g := by
  unfold profile; norm_num

/-- The anchored product at normal incidence is the gain times the outgoing profile, so the
normal return integrates to the gain for every skin state (by `profile_mean`). -/
theorem anchored_one {b c g μo : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g) :
    anchored b c g 1 μo = normalGain * profile b c g μo := by
  unfold anchored
  rw [profile_one]
  have := (normalizer_pos hb hc hg).ne'
  field_simp

theorem anchored_swap (b c g μi μo : ℚ) : anchored b c g μi μo = anchored b c g μo μi := by
  unfold anchored; ring

/-- The anchored kernel keeps the pointwise layer budget: it is the capped kernel with the
target scaled by a nonnegative constant. -/
theorem anchored_budget {b c g ρ Ti To Tn μi μo : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hr : 0 ≤ ρ) (hi : 0 ≤ Ti) (ho : 0 ≤ To) (hn : 0 ≤ Tn)
    (i : μi ∈ Set.Icc (0 : ℚ) 1) (o : μo ∈ Set.Icc (0 : ℚ) 1) :
    min (min Ti To) (Tn * ρ * anchored b c g μi μo) ∈ Set.Icc 0 (min Ti To) :=
  ⟨le_min (le_min hi ho) (mul_nonneg (mul_nonneg hn hr) (mul_nonneg
    (mul_nonneg (profile_nonneg hb hc hg i) (profile_nonneg hb hc hg o))
    (mul_nonneg (normalizer_pos hb hc hg).le (by norm_num [normalGain])))), min_le_left _ _⟩

/-- SPEC: EXT-004 skin, skin.h lbs_skin_radius_rough_mm, in mm.
ell and d are in cm, r is perceptual roughness. -/
def radius (τ v ell d r : ℚ) : ℚ :=
  let scale := 1 + τ * (325941/1000000 + 155416/1000000 * (τ/(1+τ))) *
      (1 + 831533/1000000*v)^2
  10 * (ell * (175159/1000000 / max v (1/10000) + 1882436/1000000) / scale +
    14011/1000000*d) * (1 - 58289/1000000*r^2)

theorem radius_pos {τ v ell d r : ℚ} (ht : 0 ≤ τ) (hv : 0 ≤ v) (he : 0 < ell)
    (hd : 0 < d) (hr : r ∈ Set.Icc (0 : ℚ) 1) : 0 < radius τ v ell d r := by
  have h : 0 < 1 - 58289/1000000*r^2 := by
    have : r^2 ≤ 1 := pow_le_one₀ hr.1 hr.2
    linarith
  unfold radius
  exact mul_pos (by positivity) h

theorem moment2 :
    ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) ^ 2 = 1 / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(2 / 3) * x * (1 - x) ^ 3 - 2 / 12 * (1 - x) ^ 4)
        (2 * x * (1 - x) ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 3
    have h2 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 4
    have h3 := (((hasDerivAt_id x).const_mul (-(2 / 3) : ℝ)).mul h1).sub (h2.const_mul (2 / 12 : ℝ))
    convert h3 using 1
    · ext y; simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [id]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num


theorem moment4 :
    ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) ^ 4 = 1 / 15 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(2 / 5) * x * (1 - x) ^ 5 - 2 / 30 * (1 - x) ^ 6)
        (2 * x * (1 - x) ^ 4) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 5
    have h2 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 6
    have h3 := (((hasDerivAt_id x).const_mul (-(2 / 5) : ℝ)).mul h1).sub (h2.const_mul (2 / 30 : ℝ))
    convert h3 using 1
    · ext y; simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [id]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num


theorem moment10 :
    ∫ x in (0 : ℝ)..1, 2 * x * (1 - x) ^ 10 = 1 / 66 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -(2 / 11) * x * (1 - x) ^ 11 - 2 / 132 * (1 - x) ^ 12)
        (2 * x * (1 - x) ^ 10) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 11
    have h2 := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow 12
    have h3 := (((hasDerivAt_id x).const_mul (-(2 / 11) : ℝ)).mul h1).sub (h2.const_mul (2 / 132 : ℝ))
    convert h3 using 1
    · ext y; simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [id]; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- Before the transmission cap, the normalized shape has unit cosine mean
for all nonnegative weights, including those interpolated between knots. -/
theorem profile_mean {b c g : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 0 ≤ g) :
    (∫ μ in (0:ℝ)..1, 2*μ * (((1-(1-μ)^2) + b*((1-μ)^2-(1-μ)^4) +
      c*((1-μ)^4-(1-μ)^10) + g*(1-μ)^10) / (5/6+b/10+c*(17/330)+g/66))) = 1 := by
  let Z := 5/6+b/10+c*(17/330)+g/66
  have hz : 0 < Z := by unfold Z; positivity
  have e : (fun μ : ℝ => 2*μ * (((1-(1-μ)^2) + b*((1-μ)^2-(1-μ)^4) +
      c*((1-μ)^4-(1-μ)^10) + g*(1-μ)^10) / Z)) =
      fun μ => (2*μ + (b-1)*(2*μ*(1-μ)^2) + (c-b)*(2*μ*(1-μ)^4) +
        (g-c)*(2*μ*(1-μ)^10)) / Z := by ext; ring
  have h : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
  rw [e, intervalIntegral.integral_div]
  repeat rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, moment2, moment4, moment10, div_eq_iff hz.ne']
  unfold Z
  ring


/-- SPEC: EXT-004. Elastic BRDF times π. Inputs highlight and below are
reciprocal microfacet responses (coat and combined underlying highlights).
C is the coat pass, D the ordinary diffuse return through both layers, M
the attenuated metal compensation, H the attenuated thin-sheet return.
These include their material fractions. The separate skin fraction is w. -/
def reflection (highlight below Ci Co Di Do Mi Mo Hi Ho w b c g ρ Ti To Tn μi μo : ℚ) : ℚ :=
  highlight + min Ci Co * below + min Di Do + min Mi Mo + min Hi Ho +
    w * kernel b c g ρ Ti To Tn μi μo

/-- Direction swap for all reflected elastic components assuming reciprocal
microfacet lobes. No assumption that the directional throughputs are equal. -/
theorem reflection_swap (highlight below Ci Co Di Do Mi Mo Hi Ho w b c g ρ Ti To Tn μi μo : ℚ) :
    reflection highlight below Ci Co Di Do Mi Mo Hi Ho w b c g ρ Ti To Tn μi μo =
    reflection highlight below Co Ci Do Di Mo Mi Ho Hi w b c g ρ To Ti Tn μo μi := by
  unfold reflection
  rw [min_comm Ci Co, min_comm Di Do, min_comm Mi Mo, min_comm Hi Ho, swap]

/-- For finite nonnegative rounded products and nonnegative target, even
a large error in the target cannot overspend either exact transmission
by more than the respective transmission product error. -/
theorem rounded_cap_budget {ti to' Ti To x ei eo : ℚ}
    (hi : 0 ≤ ti) (ho : 0 ≤ to') (hx : 0 ≤ x)
    (di : |ti - Ti| ≤ ei) (do' : |to' - To| ≤ eo) :
    min (min ti to') x ∈ Set.Icc 0 (min (Ti+ei) (To+eo)) := by
  have i := (abs_le.mp di).2
  have o := (abs_le.mp do').2
  exact ⟨le_min (le_min hi ho) hx, (min_le_left _ _).trans
    (min_le_min (by linarith) (by linarith))⟩

/-- Any nonnegative cosine quadrature normalized to one preserves the
pointwise budget. This also applies to the spectral lane mixture. -/
theorem integrated_budget {n : ℕ} (weights values : Fin n → ℚ) (T : ℚ)
    (hw : ∀ i, 0 ≤ weights i) (h1 : ∑ i, weights i = 1)
    (hc : ∀ i, values i ≤ T) : ∑ i, weights i * values i ≤ T := by
  calc
    _ ≤ ∑ i, weights i * T :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ = T := by rw [← Finset.sum_mul, h1, one_mul]

end MtlxSpec.LightBsdfSkinResponse

namespace MtlxSpec.LightBsdfSkinResponse
open MtlxSpec.LightBsdf MtlxSpec.Certified MtlxSpec.Transport

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_skin_pass.
The transition starts at the certified cosine floor and spans 1/512. -/
def grazingPass (μ raw : ℚ) : ℚ := max 0 (1 - max (9 - 512 * μ) raw)

theorem grazingPass_floor {μ raw : ℚ} (h : μ ≤ 1/64) : grazingPass μ raw = 0 := by
  unfold grazingPass
  exact max_eq_left (by linarith [le_max_left (9 - 512 * μ) raw])

/-- The new pass plus the actual GGX highlight fits one unit of energy.
The same cell certificates as EXT-003 suffice, independently of the ramp slope. -/
theorem grazingPass_budget (h : ReflBoundCertificates) (μ α f0 : ℝ)
    (hm : 0 < μ) (hm1 : μ ≤ 1) (ha : 1/64 ≤ α) (ha1 : α ≤ 1)
    (hf : 0 ≤ f0) (hf1 : f0 ≤ 1) :
    reflAlbedo μ α f0 + max 0 (1 - max (9 - 512 * μ)
      (f0 * aUpper μ α + (1 - f0) * bUpper μ α)) ≤ 1 := by
  have hu := (reflAlbedo_unit μ α f0 hm hm1 hf hf1).2
  rw [add_max]
  refine max_le (by simpa using hu) ?_
  rw [← le_sub_iff_add_le', sub_le_sub_iff_left]
  by_cases hμ : 1/64 ≤ μ
  · apply le_max_of_le_right
    rw [reflAlbedo_split μ α f0 hm hm1]
    have hA := reflAlbedo_white_le h μ α hμ hm1 ha ha1
    have hB := reflAlbedo_black_le h μ α hμ hm1 ha ha1
    nlinarith [mul_le_mul_of_nonneg_left hA hf, mul_le_mul_of_nonneg_left hB (sub_nonneg.2 hf1)]
  · apply le_max_of_le_left
    linarith

end MtlxSpec.LightBsdfSkinResponse

namespace MtlxSpec.LightBsdfSkinResponse
open MtlxSpec.LightBsdf MtlxSpec.Certified MtlxSpec.Transport

/-- SPEC: EXT-004 skin, Schlick black endpoint on the original grazing strip box. -/
def stripCell (j : ℕ) : RocqCellNumbers :=
  ⟨1/16384, 1/32, j/64, (j+1)/64, 0, 0, 0⟩

/-- SPEC: EXT-004 skin, extension boxes for the low-roughness grazing strip: the `α` columns
`j = 1..4` and `μ` columns `i = 4..10` (`μ ∈ [i/128, (i+1)/128]`). -/
def stripCellExt (j i : ℕ) : RocqCellNumbers :=
  ⟨i/128, (i+1)/128, j/64, (j+1)/64, 0, 0, 0⟩

/-- SPEC: EXT-004 skin, minimum of 1/(1+4α) on either cell of row `j`. -/
def stripTarget (j : ℕ) : ℚ := 16 / (17 + j)

/-- Checked by certify-lightbsdf-bounds.py --kinds G: the 63 original boxes and the 28
low-roughness extension boxes. -/
def StripCertificates : Prop :=
  (∀ j : ℕ, 1 ≤ j → j < 64 →
    ∃ t : RocqParamTree, RocqReflParamCertificate (stripCell j) (stripTarget j) t) ∧
  (∀ j i : ℕ, 1 ≤ j → j ≤ 4 → 4 ≤ i → i ≤ 10 →
    ∃ t : RocqParamTree, RocqReflParamCertificate (stripCellExt j i) (stripTarget j) t)

/-- SPEC: EXT-004 skin, additional grazing strip pass. On the low-roughness extension
`α < 5/64`, `μ ∈ [1/16384, 11/128]` it is the direct certified pass; on the original
overlap for larger `α` it fades out as `min(2 - 64 μ, ·)`. The runtime takes its
maximum with the layer's own certified pass (`stripApplyR`). -/
def stripPass (μ α f0 : ℚ) : ℚ :=
  let s := (1 - f0) * (4 * α / (1 + 4 * α))
  if 1/16384 ≤ μ ∧ μ ≤ 11/128 ∧ α < 5/64 then s
  else if 1/16384 ≤ μ ∧ μ ≤ 1/32 then min (2 - 64 * μ) s
  else 0

/-- The grazing pass LightRT evaluates, including the old guard pass `old`:
the extension takes the larger of `old` and the direct strip, the low-cosine
region returns the direct strip, the overlap takes the larger of `old` and the
faded strip, and elsewhere it is `old`. -/
noncomputable def stripApplyR (μ α f0 old : ℝ) : ℝ :=
  if 1/16384 ≤ μ ∧ μ ≤ 11/128 ∧ α < 5/64 then
    max old ((1 - f0) * (4 * α / (1 + 4 * α)))
  else if 1/16384 ≤ μ ∧ μ ≤ 1/64 then
    (1 - f0) * (4 * α / (1 + 4 * α))
  else if 1/16384 ≤ μ ∧ μ < 1/32 then
    max old (min (2 - 64 * μ) ((1 - f0) * (4 * α / (1 + 4 * α))))
  else old

/-- Every point of `[lo/N, (hi+1)/N]` lies in a closed grid interval `[i/N, (i+1)/N]`
with `lo ≤ i ≤ hi`. -/
theorem grid_cell_bounded (N : ℕ) (hN : 0 < N) (x : ℝ) (lo hi : ℕ)
    (h0 : (lo:ℝ) / N ≤ x) (h1 : x ≤ ((hi:ℝ) + 1) / N) (hlo : lo ≤ hi) :
    ∃ i : ℕ, lo ≤ i ∧ i ≤ hi ∧ (i:ℝ) / N ≤ x ∧ x ≤ ((i:ℝ) + 1) / N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ x := le_trans (by positivity) h0
  by_cases hle : ⌊x * (N:ℝ)⌋₊ ≤ hi
  · refine ⟨⌊x * (N:ℝ)⌋₊, ?_, hle, ?_, ?_⟩
    · apply Nat.le_floor
      rw [div_le_iff₀ hNr] at h0
      linarith
    · rw [div_le_iff₀ hNr]
      have := Nat.floor_le (show 0 ≤ x * (N:ℝ) by positivity)
      linarith
    · rw [le_div_iff₀ hNr]
      have := Nat.lt_floor_add_one (x * (N:ℝ))
      linarith
  · have hfloor_gt : hi < ⌊x * (N:ℝ)⌋₊ := lt_of_not_ge hle
    have hhi1 : ((hi:ℝ) + 1) ≤ x * (N:ℝ) := by
      have hle' := Nat.floor_le (show 0 ≤ x * (N:ℝ) by positivity)
      have hge' : ((hi:ℝ) + 1) ≤ (⌊x * (N:ℝ)⌋₊ : ℝ) := by
        have hlt : hi + 1 ≤ ⌊x * (N:ℝ)⌋₊ := Nat.lt_iff_add_one_le.mp hfloor_gt
        exact_mod_cast hlt
      linarith
    refine ⟨hi, hlo, le_rfl, ?_, h1⟩
    · rw [div_le_iff₀ hNr]
      linarith

theorem strip_black (h : StripCertificates) (μ α : ℝ) (hm : 1/16384 ≤ μ)
    (hm1 : μ ≤ 1/32) (ha : 1/64 ≤ α) (ha1 : α ≤ 1) :
    reflAlbedo μ α 0 ≤ 1 / (1 + 4 * α) := by
  obtain ⟨j, hj1, hj, lo, hi⟩ := grid_cell 64 (by norm_num) α 1 (by norm_num; linarith)
    ha1 (by norm_num)
  simp only [Nat.cast_ofNat] at lo hi
  obtain ⟨t, hc⟩ := h.1 j hj1 hj
  have inv : ReflBoxInv (stripCell j) := by norm_num [ReflBoxInv, stripCell]
  refine (reflAlbedo_le_of_rocq _ t _ inv hc μ α 0 ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  rotate_left 6
  · unfold stripTarget
    push_cast
    have : 0 < α := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  all_goals norm_num [stripCell]
  all_goals assumption

/-- SPEC: EXT-004 skin, the black endpoint on the full extended strip domain for `α < 5/64`. -/
theorem strip_black_ext (h : StripCertificates) (μ α : ℝ) (hm : 1/16384 ≤ μ)
    (hm1 : μ ≤ 11/128) (ha : 1/64 ≤ α) (ha1 : α < 5/64) :
    reflAlbedo μ α 0 ≤ 1 / (1 + 4 * α) := by
  by_cases hμ : μ ≤ 1/32
  · exact strip_black h μ α hm hμ (by linarith) (by linarith)
  · have hμlo : (4:ℝ) / 128 ≤ μ := by norm_num; linarith [not_le.mp hμ]
    have hμhi : μ ≤ ((10:ℕ) + 1 : ℝ) / 128 := by push_cast; linarith
    obtain ⟨i, hi4, hi10, hmu0, hmu1⟩ :=
      grid_cell_bounded 128 (by norm_num) μ 4 10 hμlo hμhi (by norm_num)
    obtain ⟨j, hj1, hj, lo, hi⟩ := grid_cell 64 (by norm_num) α 1 (by norm_num; linarith)
      (by linarith) (by norm_num)
    simp only [Nat.cast_ofNat] at lo hi
    have hj4 : j ≤ 4 := by
      have : (j:ℝ) < 5 := by linarith [lo, ha1]
      have : j < 5 := by exact_mod_cast this
      omega
    obtain ⟨t, hc⟩ := h.2 j i hj1 hj4 hi4 hi10
    have inv : ReflBoxInv (stripCellExt j i) := by
      refine ⟨by norm_num [stripCellExt], by norm_num [stripCellExt], ?_,
        by norm_num [stripCellExt]⟩
      change ((i:ℚ) + 1) / 128 ≤ 1
      have hi128 : i + 1 ≤ 128 := by omega
      have : (i:ℚ) + 1 ≤ 128 := by exact_mod_cast hi128
      rw [div_le_one (by norm_num)]
      exact this
    refine (reflAlbedo_le_of_rocq _ t _ inv hc μ α 0 ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
    rotate_left 6
    · unfold stripTarget
      push_cast
      have : 0 < α := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    all_goals norm_num [stripCellExt]
    all_goals assumption

/-- SPEC: EXT-004 skin, direct certified strip pass on `[1/16384, 1/32]`. -/
theorem strip_direct_budget (h : StripCertificates) (μ α f0 : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1/32) (ha : 1/64 ≤ α) (ha1 : α ≤ 1)
    (hf : 0 ≤ f0) (hf1 : f0 ≤ 1) :
    reflAlbedo μ α f0 + (1 - f0) * (4 * α / (1 + 4 * α)) ≤ 1 := by
  have hm0 : 0 < μ := by linarith
  have hm' : μ ≤ 1 := by linarith
  have hw := (reflAlbedo_unit μ α 1 hm0 hm' zero_le_one le_rfl).2
  have hb := strip_black h μ α hm hm1 ha ha1
  have he : 4 * α / (1 + 4 * α) = 1 - 1 / (1 + 4 * α) := by
    have : 0 < α := by linarith
    field_simp
    ring
  rw [he, reflAlbedo_split μ α f0 hm0 hm']
  nlinarith [mul_le_mul_of_nonneg_left hw hf, mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hf1)]

/-- SPEC: EXT-004 skin, direct certified strip pass on the extended low-roughness domain
`α < 5/64`. -/
theorem strip_ext_budget (h : StripCertificates) (μ α f0 : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 11/128) (ha : 1/64 ≤ α) (ha1 : α < 5/64)
    (hf : 0 ≤ f0) (hf1 : f0 ≤ 1) :
    reflAlbedo μ α f0 + (1 - f0) * (4 * α / (1 + 4 * α)) ≤ 1 := by
  have hm0 : 0 < μ := by linarith
  have hm' : μ ≤ 1 := by linarith
  have hw := (reflAlbedo_unit μ α 1 hm0 hm' zero_le_one le_rfl).2
  have hb := strip_black_ext h μ α hm hm1 ha ha1
  have he : 4 * α / (1 + 4 * α) = 1 - 1 / (1 + 4 * α) := by
    have : 0 < α := by linarith
    field_simp
    ring
  rw [he, reflAlbedo_split μ α f0 hm0 hm']
  nlinarith [mul_le_mul_of_nonneg_left hw hf, mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hf1)]

/-- SPEC: EXT-004 skin, the original overlapping fade plus any below-layer pass respects the
one-unit layer budget. -/
theorem strip_budget (h : StripCertificates) (μ α f0 : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1/32) (ha : 1/64 ≤ α) (ha1 : α ≤ 1)
    (hf : 0 ≤ f0) (hf1 : f0 ≤ 1) {old : ℝ} (ho : reflAlbedo μ α f0 + old ≤ 1) :
    reflAlbedo μ α f0 + max old (min (2 - 64 * μ) ((1 - f0) * (4 * α / (1 + 4 * α)))) ≤ 1 := by
  rw [add_max]
  refine max_le ho ?_
  apply le_trans (add_le_add_right (min_le_right _ _) _)
  exact strip_direct_budget h μ α f0 hm hm1 ha ha1 hf hf1

/-- SPEC: EXT-004 skin, the full LightRT strip pass (`stripApplyR`) respects the one-unit
layer budget for any below-layer (old) pass that does too. -/
theorem strip_apply_budget (h : StripCertificates) (μ α f0 : ℝ)
    (_hm : 1/16384 ≤ μ) (_hm1 : μ ≤ 1) (ha : 1/64 ≤ α) (ha1 : α ≤ 1)
    (hf : 0 ≤ f0) (hf1 : f0 ≤ 1) {old : ℝ}
    (ho : reflAlbedo μ α f0 + old ≤ 1) :
    reflAlbedo μ α f0 + stripApplyR μ α f0 old ≤ 1 := by
  unfold stripApplyR
  by_cases h_ext : 1/16384 ≤ μ ∧ μ ≤ 11/128 ∧ α < 5/64
  · rw [ite_eq_left h_ext]
    rw [add_max]
    exact max_le ho (strip_ext_budget h μ α f0 h_ext.1 h_ext.2.1 ha h_ext.2.2 hf hf1)
  · rw [ite_eq_right h_ext]
    by_cases h_low : 1/16384 ≤ μ ∧ μ ≤ 1/64
    · rw [ite_eq_left h_low]
      exact strip_direct_budget h μ α f0 h_low.1 (by linarith [h_low.2]) ha ha1 hf hf1
    · rw [ite_eq_right h_low]
      by_cases h_tap : 1/16384 ≤ μ ∧ μ < 1/32
      · rw [ite_eq_left h_tap]
        exact strip_budget h μ α f0 h_tap.1 (le_of_lt h_tap.2) ha ha1 hf hf1 ho
      · rw [ite_eq_right h_tap]
        exact ho

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_skin_f0. Interface F0 of the skin
surface: the air/skin Fresnel F0 without a coat, blended toward the coat/skin
Fresnel F0 by the coat weight. `ns` and `nc` are the clamped specular and coat
indices (positive), `sw` and `cw` the clamped specular and coat weights. -/
def skinF0 (ns nc sw cw : ℚ) : ℚ :=
  sw * ((1 - cw) * (((ns - 1) / (ns + 1)) ^ 2) +
        cw * (((nc - ns) / (nc + ns)) ^ 2))

/-- The same interface F0 over the reals, for the energy theorem. -/
noncomputable def skinF0R (ns nc sw cw : ℝ) : ℝ :=
  sw * ((1 - cw) * (((ns - 1) / (ns + 1)) ^ 2) +
        cw * (((nc - ns) / (nc + ns)) ^ 2))

theorem skinF0_cast (ns nc sw cw : ℚ) :
    ((skinF0 ns nc sw cw : ℚ) : ℝ) = skinF0R ns nc sw cw := by
  unfold skinF0 skinF0R
  push_cast
  rfl

theorem skinF0R_mem {ns nc sw cw : ℝ} (hns : 0 < ns) (hnc : 0 < nc)
    (hsw : sw ∈ Set.Icc (0 : ℝ) 1) (hcw : cw ∈ Set.Icc (0 : ℝ) 1) :
    skinF0R ns nc sw cw ∈ Set.Icc (0 : ℝ) 1 := by
  have hsp : 0 < ns + 1 := by linarith
  have hnp : 0 < nc + ns := by linarith
  have h1lo : -1 ≤ (ns - 1) / (ns + 1) := by
    rw [le_div_iff₀ hsp]; linarith
  have h1hi : (ns - 1) / (ns + 1) ≤ 1 := by
    rw [div_le_one hsp]; linarith
  have h2lo : -1 ≤ (nc - ns) / (nc + ns) := by
    rw [le_div_iff₀ hnp]; linarith
  have h2hi : (nc - ns) / (nc + ns) ≤ 1 := by
    rw [div_le_one hnp]; linarith
  have hsq1 : ((ns - 1) / (ns + 1)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1hi) (by linarith : 0 ≤ 1 + (ns - 1) / (ns + 1))]
  have hsq2 : ((nc - ns) / (nc + ns)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2hi) (by linarith : 0 ≤ 1 + (nc - ns) / (nc + ns))]
  have hs1 : 0 ≤ ((ns - 1) / (ns + 1)) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ ((nc - ns) / (nc + ns)) ^ 2 := sq_nonneg _
  have hmix0 : 0 ≤ (1 - cw) * ((ns - 1) / (ns + 1)) ^ 2 + cw * ((nc - ns) / (nc + ns)) ^ 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hcw.2) hs1) (mul_nonneg hcw.1 hs2)
  have hmix : (1 - cw) * ((ns - 1) / (ns + 1)) ^ 2 + cw * ((nc - ns) / (nc + ns)) ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq1 (sub_nonneg.mpr hcw.2),
               mul_le_mul_of_nonneg_left hsq2 hcw.1]
  constructor
  · unfold skinF0R
    exact mul_nonneg hsw.1 hmix0
  · unfold skinF0R
    calc sw * ((1 - cw) * ((ns - 1) / (ns + 1)) ^ 2 + cw * ((nc - ns) / (nc + ns)) ^ 2)
        ≤ 1 * 1 := mul_le_mul hsw.2 hmix hmix0 zero_le_one
      _ = 1 := by norm_num

theorem skinF0_mem {ns nc sw cw : ℚ} (hns : 0 < ns) (hnc : 0 < nc)
    (hsw : sw ∈ Set.Icc (0 : ℚ) 1) (hcw : cw ∈ Set.Icc (0 : ℚ) 1) :
    skinF0 ns nc sw cw ∈ Set.Icc (0 : ℚ) 1 := by
  have h := skinF0R_mem (ns := (ns : ℝ)) (nc := (nc : ℝ)) (sw := (sw : ℝ)) (cw := (cw : ℝ))
    (by exact_mod_cast hns) (by exact_mod_cast hnc)
    ⟨by exact_mod_cast hsw.1, by exact_mod_cast hsw.2⟩
    ⟨by exact_mod_cast hcw.1, by exact_mod_cast hcw.2⟩
  rw [← skinF0_cast] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem skinF0_budget (h : StripCertificates) (μ α ns nc sw cw : ℝ)
    (hns : 0 < ns) (hnc : 0 < nc) (hsw : sw ∈ Set.Icc (0 : ℝ) 1)
    (hcw : cw ∈ Set.Icc (0 : ℝ) 1)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1) (ha : 1/64 ≤ α) (ha1 : α ≤ 1)
    {old : ℝ} (ho : reflAlbedo μ α (skinF0R ns nc sw cw) + old ≤ 1) :
    reflAlbedo μ α (skinF0R ns nc sw cw) +
      stripApplyR μ α (skinF0R ns nc sw cw) old ≤ 1 := by
  obtain ⟨hf0, hf1⟩ := skinF0R_mem hns hnc hsw hcw
  exact strip_apply_budget h μ α (skinF0R ns nc sw cw) hm hm1 ha ha1 hf0 hf1 ho

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_coat_skin_through.
The coat passes `tint * ((1 - w) + w * P)` to the skin, with `P` the coat's own strip pass
(its roughness `αc` and `F0`). With the coat reflection weighted by `w` and anything below the
coat at most one unit (`B ≤ 1`, the existing below-coat budget; `B` may be any real), the layer stays within one unit. -/
theorem coat_strip_budget (h : StripCertificates) (μ αc f0c w tint B : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1) (ha : 1/64 ≤ αc) (ha1 : αc ≤ 1)
    (hf : 0 ≤ f0c) (hf1 : f0c ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1) (hB1 : B ≤ 1)
    {old : ℝ} (ho0 : 0 ≤ old) (ho : reflAlbedo μ αc f0c + old ≤ 1) :
    w * reflAlbedo μ αc f0c +
      tint * ((1 - w) + w * stripApplyR μ αc f0c old) * B ≤ 1 := by
  set P := stripApplyR μ αc f0c old with hPdef
  have hP : reflAlbedo μ αc f0c + P ≤ 1 :=
    strip_apply_budget h μ αc f0c hm hm1 ha ha1 hf hf1 ho
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    unfold stripApplyR
    split_ifs with h1 h2 h3
    · exact le_trans ho0 (le_max_left _ _)
    · exact mul_nonneg (sub_nonneg.mpr hf1) (div_nonneg (by positivity) (by positivity))
    · exact le_max_of_le_left ho0
    · exact ho0
  have hm0 : 0 < μ := by linarith
  have hA0 := (reflAlbedo_unit μ αc f0c hm0 (by linarith) hf hf1).1
  have hX0 : 0 ≤ (1 - w) + w * P := by nlinarith
  have hX : (1 - w) + w * P ≤ 1 - w * reflAlbedo μ αc f0c := by nlinarith
  have hTB : tint * ((1 - w) + w * P) * B ≤ (1 - w) + w * P := by
    have : tint * B ≤ 1 := by nlinarith
    nlinarith
  linarith

/-- With no coat the coat factor is the tint alone; with full weight and no strip extension it is
the old pass. Both ends of `coat_strip_budget` reduce to the existing statements. -/
theorem coat_strip_weight_zero (tint P : ℝ) : tint * ((1 - 0) + 0 * P) = tint := by ring

end MtlxSpec.LightBsdfSkinResponse
