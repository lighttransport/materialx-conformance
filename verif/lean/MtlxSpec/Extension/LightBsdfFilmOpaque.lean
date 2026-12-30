import MtlxSpec.Extension.LightBsdfFilmMetal
import MtlxSpec.Extension.LightBsdfWeights

/-! EXT-SUPPORT: EXT-004 — opaque films at one prepared wavelength.
The dielectric reserve is computed at normal incidence. At other incidences
the implementation clips the film response to the reserved Schlick curve. -/
namespace MtlxSpec.Extension.LightBsdfFilm
open MtlxSpec.Certified MtlxSpec.Transport MtlxSpec.LightBsdf MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def envelope (a b : ℝ) := max (((a+b)/(1+a*b))^2) (((a-b)/(1-a*b))^2)

theorem amp_strict {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : amp u v ^ 2 < 1 := by
  rw [amp, div_pow, div_lt_one (by positivity)]
  nlinarith [mul_pos hu hv]

theorem envelope_bounds {a b s : ℝ} (ha : a^2 < 1) (hb : b^2 < 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : airy a b s ≤ envelope a b ∧ envelope a b ≤ 1 := by
  have h : (a*b)^2 < 1 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg b)]
  have h0 : 0 < (1+a*b)^2 := pow_pos (by nlinarith [sq_nonneg (1+a*b)]) _
  have h1 : 0 < (1-a*b)^2 := pow_pos (by nlinarith [sq_nonneg (1-a*b)]) _
  have hd : 0 < (1+a*b)^2-4*a*b*s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr (min_le_left ((1+a*b)^2) ((1-a*b)^2))),
      mul_nonneg hs (sub_nonneg.mpr (min_le_right ((1+a*b)^2) ((1-a*b)^2))), lt_min h0 h1]
  have he : (a+b)^2 ≤ envelope a b * (1+a*b)^2 := by
    rw [← div_le_iff₀ h0, ← div_pow]
    exact le_max_left _ _
  have hf : (a-b)^2 ≤ envelope a b * (1-a*b)^2 := by
    rw [← div_le_iff₀ h1, ← div_pow]
    exact le_max_right _ _
  constructor
  · rw [airy, ite_eq_right hd.not_ge, div_le_iff₀ hd]
    have hx := sub_nonneg.mpr hs1
    linear_combination (1-s)*he + s*hf
  · rw [envelope, max_le_iff, div_pow, div_pow, div_le_one h0, div_le_one h1]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

def indexOfF0 (r : ℝ) := (1+Real.sqrt r)/(1-Real.sqrt r)
def normalMax (r nf : ℝ) := envelope (amp 1 nf) (amp nf (indexOfF0 r))
def margin (r : ℝ) := 1/50 + max 0 (1-25*r)/8
/-- SPEC: LightRT lightbsdf.h lb_film_margin. Extra reserve for nearly
matched bases, tapered by the maximum normal reflectance. -/
def grazingMargin (r e : ℝ) :=
  margin r + (1/8 * max 0 (1-250*r)) * max 0 (min 1 (min (12*e) (2-8*e)))

theorem grazingMargin_bounds {r : ℝ} (hr : 0 ≤ r) (e : ℝ) :
    0 ≤ grazingMargin r e ∧ grazingMargin r e ≤ 27/100 := by
  have aux (k : ℝ) (hk : 0 ≤ k) : max 0 (1-k*r) ≤ 1 :=
    max_le zero_le_one (by linarith [mul_nonneg hk hr])
  have ht : max 0 (min 1 (min (12*e) (2-8*e))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  unfold grazingMargin margin
  constructor
  · positivity
  · have ha := mul_le_of_le_one_right
      (show 0 ≤ (1:ℝ)/8 * max 0 (1-250*r) by positivity) ht
    linarith [aux 25 (by norm_num),aux 250 (by norm_num)]

theorem grazingMargin_off {r e : ℝ} (h : 1/250 ≤ r ∨ 1/4 ≤ e ∨ e ≤ 0) :
    grazingMargin r e = margin r := by
  unfold grazingMargin
  rcases h with h|h|h
  · rw [max_eq_left (by linarith : 1-250*r ≤ 0)]; ring
  · rw [max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith : 2-8*e ≤ 0)))]; ring
  · rw [max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith : 12*e ≤ 0)))]; ring

def reserve (r nf : ℝ) := normalMax r nf + grazingMargin r (normalMax r nf) * (1-normalMax r nf)
def budget (r nf w : ℝ) := r + w*(reserve r nf-r)
def highlight (r c : ℝ) := r + (1-r)*(1-c)^5
def blend (w x y : ℝ) := (1-w)*x+w*y

theorem reserve_bounds {r nf : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hn : 0 < nf) :
    r ≤ reserve r nf ∧ reserve r nf ≤ 1 := by
  have ht : Real.sqrt r < 1 := by nlinarith [Real.sq_sqrt hr]
  have hd := sub_pos.mpr ht
  have hi : 0 < indexOfF0 r := by unfold indexOfF0; positivity
  have h := envelope_bounds (amp_strict zero_lt_one hn) (amp_strict hn hi)
    (le_refl (0:ℝ)) zero_le_one
  have hx : amp 1 (indexOfF0 r) = -Real.sqrt r := by
    unfold amp indexOfF0
    field_simp
    ring
  rw [airy_zero zero_lt_one hn hi, hx, neg_sq, Real.sq_sqrt hr] at h
  change r ≤ normalMax r nf ∧ normalMax r nf ≤ 1 at h
  have hm := grazingMargin_bounds hr (normalMax r nf)
  have hle := hm.2.trans (by norm_num : (27:ℝ)/100 ≤ 1)
  unfold reserve
  constructor
  · linarith [h.1, mul_nonneg hm.1 (sub_nonneg.mpr h.2)]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr h.2) hle]

theorem budget_bounds {r nf w : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hn : 0 < nf)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) : r ≤ budget r nf w ∧ budget r nf w ≤ 1 := by
  obtain ⟨h,h'⟩ := reserve_bounds hr hr1 hn
  unfold budget
  constructor <;> nlinarith

def plastic (r nf w d nm c : ℝ) :=
  blend w (highlight r c) (min (filmR (1/indexOfF0 r) c nf d nm) (highlight (reserve r nf) c))

theorem plastic_cap (r nf w d nm c : ℝ) (hw : 0 ≤ w) :
    plastic r nf w d nm c ≤ highlight (budget r nf w) c := by
  unfold plastic blend
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) hw)).trans_eq ?_
  unfold highlight budget
  ring

def conductor (r nf w d nm c : ℝ) :=
  let x := min (999/1000 : ℝ) (max 0 r)
  blend w (highlight r c) (metalPower (metalN x) (metalK x) c nf d nm)

theorem blend_unit {w x y : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    blend w x y ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hx.1) (mul_nonneg hw.1 hy.1),
    by unfold blend; nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hx.2),
      mul_nonneg hw.1 (sub_nonneg.mpr hy.2)]⟩

theorem highlight_unit {r c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    highlight r c ∈ Set.Icc (0:ℝ) 1 := by
  have hp : (1-c)^5 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hc.2) _, pow_le_one₀ (sub_nonneg.mpr hc.2) (by linarith [hc.1])⟩
  unfold highlight
  exact ⟨add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) hp.1),
    by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp.2)]⟩

def incidence (μ α : ℝ) (p : ℝ × ℝ) :=
  dot (albedoView μ) (anisotropicCapHalf α α (albedoView μ) p.1 p.2)

def filmAlbedo (μ α : ℝ) (F : ℝ → ℝ) :=
  ∫ p : ℝ × ℝ, F (incidence μ α p) * reflResponse μ α 1 p.1 p.2 ∂capInputMeasure

theorem response_factor (μ α r u v : ℝ) :
    reflResponse μ α r u v = highlight r (incidence μ α (u,v)) * reflResponse μ α 1 u v := by
  rw [reflResponse_eq, reflResponse_eq μ α 1, sub_self, zero_mul, add_zero, one_mul]
  rfl

theorem filmAlbedo_le {μ α r : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (F : ℝ → ℝ) (hF : Measurable F)
    (h : ∀ c ∈ Set.Icc (0:ℝ) 1, 0 ≤ F c ∧ F c ≤ highlight r c) :
    filmAlbedo μ α F ≤ reflAlbedo μ α r := by
  have hm : Measurable (incidence μ α) := by
    have hh := idealHalf_measurable α α (albedoView μ)
    unfold incidence dot
    fun_prop
  have hp : ∀ᵐ p : ℝ × ℝ ∂capInputMeasure,
      0 ≤ F (incidence μ α p) * reflResponse μ α 1 p.1 p.2 ∧
      F (incidence μ α p) * reflResponse μ α 1 p.1 p.2 ≤ reflResponse μ α r p.1 p.2 := by
    change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict
      (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
    have hw := (reflResponse_unit μ α 1 p.1 p.2 hμ hμ1 zero_le_one le_rfl hp.2.1 hp.2.2.le).1
    have hx := h (incidence μ α p) ⟨anisotropicCapHalf_incidence_nonneg α α (albedoView μ)
      hμ p.1 p.2 hp.2.1 hp.2.2.le, albedoCap_incidence_le_one μ α p.1 p.2 hμ.le hμ1⟩
    rw [response_factor μ α r]
    exact ⟨mul_nonneg hx.1 hw, mul_le_mul_of_nonneg_right hx.2 hw⟩
  have hi := reflResponse_integrable μ α r hμ hμ1 hr.1 hr.2
  apply integral_mono_ae _ hi (hp.mono fun _ h => h.2)
  apply hi.mono' ((hF.comp hm).mul (reflResponse_measurable μ α 1)).aestronglyMeasurable
  exact hp.mono fun _ h => by simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, abs_of_nonneg h.1] using h.2
private theorem airy_meas {a b s : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hs : Measurable s) : Measurable (fun c => airy (a c) (b c) (s c)) := by
  unfold airy
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop

theorem plastic_meas (r nf w d nm : ℝ) : Measurable (plastic r nf w d nm) := by
  have h : Measurable (fun c => filmR (1/indexOfF0 r) c nf d nm) := by
    unfold filmR k2 k3
    refine Measurable.ite ?_ measurable_const ?_
    · rw [Set.ofPred_or]
      apply MeasurableSet.union <;> apply measurableSet_le <;> fun_prop
    dsimp only
    apply Measurable.div _ measurable_const
    apply Measurable.add <;> apply airy_meas <;> first | fun_prop | (unfold amp; fun_prop)
  unfold plastic blend highlight
  fun_prop

private theorem root_meas : Measurable Complex.sqrt := by
  have h : Measurable (fun z : ℂ => Complex.sqrt z) := by
    simp_rw [Complex.sqrt_eq_real_add_ite]
    have hsign : Measurable (fun z : ℂ => if 0 ≤ z.im then (1:ℂ) else -1) := by
      apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) <;> fun_prop
    fun_prop
  exact h

private theorem pol_meas {u a φ : ℝ → ℝ} {y : ℝ → ℂ}
    (hu : Measurable u) (ha : Measurable a) (hy : Measurable y) (hp : Measurable φ) :
    Measurable (fun c => polarized (u c) (a c) (y c) (φ c)) := by
  unfold polarized airyComplex amp admittanceReflection
  dsimp only
  apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) <;> fun_prop

theorem conductor_meas (r nf w d nm : ℝ) : Measurable (conductor r nf w d nm) := by
  suffices h : ∀ n k, Measurable (fun c => metalPower n k c nf d nm) by
    unfold conductor blend highlight
    dsimp only
    fun_prop
  intro n k
  have hq : Measurable (fun c => passiveNormalWave n k (1-c^2)) := by
    unfold passiveNormalWave
    exact root_meas.comp (by fun_prop)
  unfold metalPower
  dsimp only
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const
  unfold unpolarizedFilmPower
  apply Measurable.div _ measurable_const
  apply Measurable.add
  · apply pol_meas <;> fun_prop
  apply Measurable.ite (measurableSet_eq_fun hq measurable_const) measurable_const
  apply pol_meas <;> first | fun_prop | (unfold substratePAdmittance; fun_prop)


theorem plastic_albedo (cert : ReflBoundCertificates) {μ α r nf w d nm : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1) (hn : 0 < nf)
    (hw : w ∈ Set.Icc (0:ℝ) 1) :
    filmAlbedo μ α (plastic r nf w d nm) ≤ albedoUpper α (budget r nf w) μ := by
  obtain ⟨hb,hb1⟩ := budget_bounds hr hr1 hn hw.1 hw.2
  refine le_trans (filmAlbedo_le hμ hμ1 ⟨hr.trans hb,hb1⟩ _ (plastic_meas _ _ _ _ _) ?_)
    (reflAlbedo_le_albedoUpper cert μ α _ hμ hμ1 (hr.trans hb) hb1)
  intro c hc
  obtain ⟨he,he1⟩ := reserve_bounds hr hr1 hn
  have hx := highlight_unit (r := reserve r nf) ⟨hr.trans he,he1⟩ hc
  have hy := filmR_mem (1/indexOfF0 r) d nm hc.1 hn.le
  exact ⟨(blend_unit hw (highlight_unit ⟨hr,hr1.le⟩ hc)
    ⟨le_min hy.1 hx.1, (min_le_left _ _).trans hy.2⟩).1, plastic_cap _ _ _ _ _ _ hw.1⟩

theorem metal_albedo (cert : ReflBoundCertificates) {μ α r nf w d nm : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (hn : 1 ≤ nf)
    (hw : w ∈ Set.Icc (0:ℝ) 1) :
    filmAlbedo μ α (conductor r nf w d nm) ≤ whiteUpper α μ := by
  refine le_trans (filmAlbedo_le hμ hμ1 ⟨zero_le_one,le_rfl⟩ _ (conductor_meas _ _ _ _ _) ?_)
    (reflAlbedo_le_whiteUpper cert μ α hμ hμ1)
  intro c hc
  simp only [highlight, sub_self, zero_mul, add_zero]
  unfold conductor
  exact blend_unit hw (highlight_unit hr hc) (metalPower_mem _ _ _ _ _ _ hc.1 hc.2 hn)

def residual (upper : ℝ) := max 0 (1-upper)

theorem layer_le {top upper base : ℝ} (hu : top ≤ upper) (ht : top ≤ 1) (hb : base ≤ 1) :
    top + residual upper * base ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ residual upper from le_max_left _ _)
  unfold residual at *
  rcases le_total 0 (1-upper) with h' | h'
  · rw [max_eq_right h'] at h ⊢
    linarith
  rw [max_eq_left h']
  simpa using ht

theorem reciprocal_residual {a b : ℝ} :
    min (residual a) (residual b) = min (residual b) (residual a) ∧
    min (residual a) (residual b) ≤ residual a := ⟨min_comm _ _, min_le_left _ _⟩

theorem blend_le {x y w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ 1) (hy : y ≤ 1) :
    blend w x y ≤ 1 := by
  unfold blend
  nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hx), mul_nonneg hw.1 (sub_nonneg.mpr hy)]

/-- At one wavelength the glass branch may be any certified unit-energy walk.
The two lower energies include diffuse/subsurface and metal compensation respectively. -/
theorem layered_energy {spec metal coat glass diffuse comp tint m t us um uc : ℝ}
    (hs : spec ≤ us) (hm : metal ≤ um) (hc : coat ≤ uc)
    (hus : us ≤ 1) (hum : um ≤ 1) (huc : uc ≤ 1)
    (hg : glass ≤ 1) (hd : diffuse ≤ 1) (hp : comp ≤ 1)
    (htint : tint ∈ Set.Icc (0:ℝ) 1) (hmix : m ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    coat + tint * residual uc *
      blend m (blend t (spec + residual us * diffuse) glass) (metal + residual um * comp) ≤ 1 := by
  rw [mul_comm tint, mul_assoc]
  apply layer_le hc (hc.trans huc)
  have h := blend_le hmix (blend_le ht (layer_le hs (hs.trans hus) hd) hg)
    (layer_le hm (hm.trans hum) hp)
  exact (mul_le_mul_of_nonneg_left h htint.1).trans (by simpa using htint.2)

/-- Disabled films retain the old Schlick lobe and its own budget, including
when the spectral path intentionally leaves the wavelength unset. -/
def dispatch (w d nm bare coated : ℝ) : ℝ :=
  if 0 < w ∧ 0 < d ∧ 0 < nm then coated else bare

theorem disabled {w d nm : ℝ} (bare coated : ℝ) (h : w ≤ 0 ∨ d ≤ 0 ∨ nm ≤ 0) :
    dispatch w d nm bare coated = bare := by
  unfold dispatch
  split
  · rcases h with h | h | h <;> linarith
  rfl

theorem prepared_f0 (w n : ℝ) : 0 ≤ clamp01 w * f0Of n ∧ clamp01 w * f0Of n ≤ 1/4 := by
  have hn := iorOf_ge_one n
  have hn' : iorOf n ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have h : f0Of n ≤ 1/4 := by
    rw [f0Of, div_pow, div_le_iff₀ (pow_pos (by linarith : 0 < iorOf n + 1) _)]
    nlinarith
  exact ⟨mul_nonneg (clamp01_nonneg _) (f0Of_unit _).1,
    (mul_le_of_le_one_left (f0Of_unit _).1 (clamp01_le_one _)).trans h⟩

private theorem upper_unit (α r μ : ℝ) : albedoUpper α r μ ≤ 1 := by
  unfold albedoUpper
  split
  · exact min_le_left _ _
  exact le_rfl

/-- Directional energy for the prepared channel. The only input energy bound
is on the independent transmission branch. The two opaque reflection bounds
come from their sampler integrals and the existing certificate interface. -/
theorem prepared_energy (cert : ReflBoundCertificates) (p : Params) (i : Fin 3)
    (μ nf w d nm glass : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hn : 1 ≤ nf) (hg : glass ≤ 1) :
    let α := alphaOf p.specular_roughness
    let r := clamp01 p.specular_weight * f0Of p.specular_ior
    let bc := clamp01 (p.base_color i)
    let k := clamp01 w
    let diffuse := blend (clamp01 p.subsurface_weight) (clamp01 p.base_weight * bc)
      (clamp01 (p.subsurface_color i))
    clamp01 p.coat_weight * reflAlbedo μ (alphaOf p.coat_roughness) (f0Of p.coat_ior) +
      coatThroughput p μ i *
        blend (clamp01 p.base_metalness)
          (blend (clamp01 p.transmission_weight)
            (filmAlbedo μ α (plastic r nf k d nm) +
              residual (albedoUpper α (budget r nf k) μ) * diffuse) glass)
          (filmAlbedo μ α (conductor bc nf k d nm) + whiteThroughput p μ * bc) ≤ 1 := by
  intro α r bc k diffuse
  have hc (x : ℝ) : clamp01 x ∈ Set.Icc (0:ℝ) 1 := ⟨clamp01_nonneg _, clamp01_le_one _⟩
  have hr := prepared_f0 p.specular_weight p.specular_ior
  have hs := plastic_albedo (α := α) (d := d) (nm := nm) cert hμ hμ1 hr.1
    (hr.2.trans_lt (by norm_num)) (zero_lt_one.trans_le hn) (hc w)
  have hm := metal_albedo (α := α) (d := d) (nm := nm) cert hμ hμ1 (hc (p.base_color i)) hn (hc w)
  have hcoat := mul_le_mul_of_nonneg_left (reflAlbedo_le_albedoUpper cert μ
    (alphaOf p.coat_roughness) _ hμ hμ1 (f0Of_unit p.coat_ior).1 (f0Of_unit _).2)
    (clamp01_nonneg p.coat_weight)
  have hu : whiteUpper α μ ≤ 1 := by
    unfold whiteUpper
    split
    · exact min_le_left _ _
    exact le_rfl
  have hd : diffuse ≤ 1 := blend_le (hc _) (mul_unit (clamp01_nonneg _)
    (clamp01_le_one _) (clamp01_nonneg _) (clamp01_le_one _)).2 (clamp01_le_one _)
  exact layered_energy hs hm hcoat (upper_unit _ _ _) hu
    ((mul_le_mul_of_nonneg_left (upper_unit _ _ _) (clamp01_nonneg _)).trans
      (by simpa using clamp01_le_one p.coat_weight)) hg hd (clamp01_le_one _)
    (coatTint_unit p.coat_weight (p.coat_color i)) (hc _) (hc _)

end
end MtlxSpec.Extension.LightBsdfFilm
