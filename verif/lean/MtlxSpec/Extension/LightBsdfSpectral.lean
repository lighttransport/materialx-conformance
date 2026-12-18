import MtlxSpec.Extension.LightBsdfBounds

/-!
EXT-SUPPORT: EXT-004 — spectral LightBSDF (`lightbsdf_spectral_surface`).

Design: `doc/design/lightbsdf-spectral.md`. Reference implementation: LightRT
`lightbsdf_spectral.h`, which evaluates the RGB model of `LightBsdf.lean` with one wavelength per
colour channel. This file proves the statements that make that sound:

* `spectrum8`: eight cosine-basis coefficients. Decoding clamps to [0,1]; mixing is exact and
  keeps a valid series valid (`s8Eval_mix`, `s8Mix_valid`); a flat spectrum decodes to its value
  (`s8Eval_flat`).
* The Sellmeier index is total: any coefficients give an index in [1.05, 3] after the model's own
  clamp (`sellmeier_lane_index_valid`), and zero coefficients select the scalar index
  (`indexAt_nondispersive`).
* `SpecParams.lane` is the `Params` of a hero set of three wavelengths, one per channel (one
  wavelength in all three when dispersive). Every channel of `surface` at every wavelength has
  directional albedo in [0,1] (`spectral_energy`, `spectral_energy_certified`), and without
  dispersion a channel depends only on its own wavelength (`lane_independent`).
* Fluorescence on a finite set of wavelength cells: the total outgoing energy never exceeds the
  reflected energy of the non-fluorescent material (`fluor_total_energy`), but the per-wavelength
  bound no longer holds (`fluor_pointwise_bound_fails`); with yield 0 it does
  (`fluorOut_noYield_le`).

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSpectral

open MtlxSpec.LightBsdf Real Finset
open scoped Classical

/-! ### `spectrum8` -/

/-- `cos (k π t)` with `t = (λ − 380) / 400`, the basis of `spectrum8`. -/
noncomputable def s8Basis (k : Fin 8) (l : ℝ) : ℝ := Real.cos ((k : ℕ) * π * ((l - 380) / 400))

/-- The unclamped series of eight coefficients at wavelength `l` (nm). -/
noncomputable def s8Eval (c : Fin 8 → ℝ) (l : ℝ) : ℝ := ∑ k, c k * s8Basis k l

/-- Reflectance of a `spectrum8`: the series clamped to [0,1] on 380-780 nm, zero outside. -/
noncomputable def s8Refl (c : Fin 8 → ℝ) (l : ℝ) : ℝ :=
  if 380 ≤ l ∧ l ≤ 780 then clamp01 (s8Eval c l) else 0

theorem s8Refl_unit (c : Fin 8 → ℝ) (l : ℝ) : 0 ≤ s8Refl c l ∧ s8Refl c l ≤ 1 := by
  unfold s8Refl
  split_ifs
  · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Blend of two spectra, componentwise on the coefficients (`spectrum8_mix`). -/
def s8Mix (a b : Fin 8 → ℝ) (w : ℝ) : Fin 8 → ℝ := fun k => a k + w * (b k - a k)

/-- Mixing in coefficient space is the mix of the series. -/
theorem s8Eval_mix (a b : Fin 8 → ℝ) (w l : ℝ) :
    s8Eval (s8Mix a b w) l = s8Eval a l + w * (s8Eval b l - s8Eval a l) := by
  have h : ∀ k, (s8Mix a b w k) * s8Basis k l =
      a k * s8Basis k l + w * (b k * s8Basis k l - a k * s8Basis k l) := fun k => by
    unfold s8Mix; ring
  simp only [s8Eval, h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

theorem clamp01_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

/-- A convex mix of two series whose values lie in [0,1] has values in [0,1], so the clamp does
not act and `spectrum8_mix` of valid spectra is the exact mix. -/
theorem s8Mix_valid {a b : Fin 8 → ℝ} {w l : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ha : 0 ≤ s8Eval a l ∧ s8Eval a l ≤ 1) (hb : 0 ≤ s8Eval b l ∧ s8Eval b l ≤ 1) :
    0 ≤ s8Eval (s8Mix a b w) l ∧ s8Eval (s8Mix a b w) l ≤ 1 ∧
      clamp01 (s8Eval (s8Mix a b w) l) = s8Eval (s8Mix a b w) l := by
  rw [s8Eval_mix]
  have h0 : 0 ≤ s8Eval a l + w * (s8Eval b l - s8Eval a l) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hw1) ha.1, mul_nonneg hw0 hb.1]
  have h1 : s8Eval a l + w * (s8Eval b l - s8Eval a l) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hw1),
      mul_le_mul_of_nonneg_left hb.2 hw0]
  exact ⟨h0, h1, clamp01_of_mem h0 h1⟩

/-- The flat spectrum of value `v` (`spectrum8_constant`). -/
def s8Flat (v : ℝ) : Fin 8 → ℝ := fun k => if k = 0 then v else 0

theorem s8Eval_flat (v l : ℝ) : s8Eval (s8Flat v) l = v := by
  unfold s8Eval s8Flat
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · simp [s8Basis]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem s8Refl_flat (v : ℝ) {l : ℝ} (hl : 380 ≤ l ∧ l ≤ 780) :
    s8Refl (s8Flat v) l = clamp01 v := by
  simp [s8Refl, hl, s8Eval_flat]

/-! ### Wavelength-dependent index -/

/-- Sellmeier `n²`; `nm` in nanometres, `c` in square micrometres. A zero denominator gives a
zero term, as in the C reference. -/
noncomputable def sellmeierN2 (b c : Fin 3 → ℝ) (nm : ℝ) : ℝ :=
  1 + ∑ i, b i * (nm / 1000) ^ 2 / ((nm / 1000) ^ 2 - c i)

/-- The index, total: the root of `max 0 n²`. -/
noncomputable def sellmeierIor (b c : Fin 3 → ℝ) (nm : ℝ) : ℝ :=
  Real.sqrt (max 0 (sellmeierN2 b c nm))

/-- All `B` zero means no dispersion: use the scalar index. -/
noncomputable def indexAt (scalar : ℝ) (b c : Fin 3 → ℝ) (nm : ℝ) : ℝ :=
  if ∀ i, b i = 0 then scalar else sellmeierIor b c nm

theorem sellmeierN2_zero (c : Fin 3 → ℝ) (nm : ℝ) : sellmeierN2 (fun _ => 0) c nm = 1 := by
  simp [sellmeierN2]

theorem indexAt_nondispersive {b : Fin 3 → ℝ} (h : ∀ i, b i = 0) (scalar : ℝ) (c : Fin 3 → ℝ)
    (nm : ℝ) : indexAt scalar b c nm = scalar := by
  simp [indexAt, h]

theorem sellmeierIor_nonneg (b c : Fin 3 → ℝ) (nm : ℝ) : 0 ≤ sellmeierIor b c nm :=
  Real.sqrt_nonneg _

theorem iorOf_between (n : ℝ) : 21/20 ≤ iorOf n ∧ iorOf n ≤ 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Any Sellmeier coefficients give a valid index once the model clamps it: no condition on
`B`, `C` or the wavelength is needed. -/
theorem sellmeier_lane_index_valid (b c : Fin 3 → ℝ) (nm : ℝ) :
    21/20 ≤ iorOf (sellmeierIor b c nm) ∧ iorOf (sellmeierIor b c nm) ≤ 3 :=
  iorOf_between _

/-! ### Hero sets -/

/-- The inputs of `lightbsdf_spectral_surface` that enter the scattering budget. Colours are
`spectrum8`; the specular and coat index may carry Sellmeier coefficients. -/
structure SpecParams where
  base_weight : ℝ
  base_color : Fin 8 → ℝ
  base_metalness : ℝ
  specular_weight : ℝ
  specular_roughness : ℝ
  specular_ior : ℝ
  specular_b : Fin 3 → ℝ
  specular_c : Fin 3 → ℝ
  transmission_weight : ℝ
  transmission_color : Fin 8 → ℝ
  subsurface_weight : ℝ
  subsurface_color : Fin 8 → ℝ
  coat_weight : ℝ
  coat_color : Fin 8 → ℝ
  coat_roughness : ℝ
  coat_ior : ℝ
  coat_b : Fin 3 → ℝ
  coat_c : Fin 3 → ℝ
  geometry_thin_walled : Bool

/-- Some Sellmeier `B` is non-zero (specular or coat). -/
def SpecParams.dispersive (p : SpecParams) : Prop :=
  (∃ i, p.specular_b i ≠ 0) ∨ (∃ i, p.coat_b i ≠ 0)

/-- The wavelength that channel `i` of a hero set carries: its own, or the hero's `nm 0` when
the material disperses. -/
noncomputable def SpecParams.laneWavelength (p : SpecParams) (nm : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if p.dispersive then nm 0 else nm i

/-- The RGB-model parameters of a hero set (`lbs_lane_params`): channel `i` holds the colours
at its wavelength, and the index is taken at the hero wavelength `nm 0`. -/
noncomputable def SpecParams.lane (p : SpecParams) (nm : Fin 3 → ℝ) : Params where
  base_weight := p.base_weight
  base_color := fun i => s8Refl p.base_color (p.laneWavelength nm i)
  base_metalness := p.base_metalness
  specular_weight := p.specular_weight
  specular_roughness := p.specular_roughness
  specular_ior := indexAt p.specular_ior p.specular_b p.specular_c (nm 0)
  transmission_weight := p.transmission_weight
  subsurface_weight := p.subsurface_weight
  subsurface_color := fun i => s8Refl p.subsurface_color (p.laneWavelength nm i)
  coat_weight := p.coat_weight
  coat_color := fun i => s8Refl p.coat_color (p.laneWavelength nm i)
  coat_roughness := p.coat_roughness
  coat_ior := indexAt p.coat_ior p.coat_b p.coat_c (nm 0)
  transmission_color := fun i => s8Refl p.transmission_color (p.laneWavelength nm i)
  geometry_thin_walled := p.geometry_thin_walled

/-- **The spectral LightBSDF conserves energy at every wavelength.** For any spectral
parameters, any hero set, any sound albedo bound, either side of the interface and every view
above the horizon, each channel (one wavelength) has directional albedo in [0,1]. -/
theorem spectral_energy (U : SplitSumUpper) (W : ThinWall) (p : SpecParams) (nm : Fin 3 → ℝ)
    (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    0 ≤ (surface U W (p.lane nm) inside θo ho0 ho1 i).energy ∧
      (surface U W (p.lane nm) inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy U W (p.lane nm) inside θo ho0 ho1 i

/-- The same for the closed-form bound, under the Rocq certificates alone. -/
theorem spectral_energy_certified (h : ReflBoundCertificates) (W : ThinWall) (p : SpecParams)
    (nm : Fin 3 → ℝ) (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    0 ≤ (surface (certifiedUpper h) W (p.lane nm) inside θo ho0 ho1 i).energy ∧
      (surface (certifiedUpper h) W (p.lane nm) inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy_certified h W (p.lane nm) inside θo ho0 ho1 i

/-- Keep only channel `i`'s colours, in every channel. -/
def _root_.MtlxSpec.LightBsdf.Params.constLane (q : Params) (i : Fin 3) : Params :=
  { q with
    base_color := fun _ => q.base_color i
    subsurface_color := fun _ => q.subsurface_color i
    coat_color := fun _ => q.coat_color i
    transmission_color := fun _ => q.transmission_color i }

/-- Channel `i` of the surface reads only channel `i`'s colours: it is the same channel of the
surface whose three channels all carry them. This is what lets a hero set load one wavelength
per channel into the RGB code. -/
theorem surface_eq_constLane (U : SplitSumUpper) (W : ThinWall) (q : Params) (inside : Bool)
    (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    surface U W q inside θo ho0 ho1 i = surface U W (q.constLane i) inside θo ho0 ho1 i := rfl

/-- Without dispersion, channel `i` of a hero set depends on its own wavelength only: changing
the other wavelengths (or the hero) leaves the channel unchanged. -/
theorem lane_independent (U : SplitSumUpper) (W : ThinWall) (p : SpecParams)
    (hp : ¬ p.dispersive) (nm nm' : Fin 3 → ℝ) (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo)
    (ho1 : θo < π/2) (i : Fin 3) (h : nm i = nm' i) :
    surface U W (p.lane nm) inside θo ho0 ho1 i = surface U W (p.lane nm') inside θo ho0 ho1 i := by
  have hsb : ∀ j, p.specular_b j = 0 := fun j => by
    by_contra hne
    exact hp (Or.inl ⟨j, hne⟩)
  have hcb : ∀ j, p.coat_b j = 0 := fun j => by
    by_contra hne
    exact hp (Or.inr ⟨j, hne⟩)
  rw [surface_eq_constLane U W (p.lane nm), surface_eq_constLane U W (p.lane nm')]
  congr 1
  simp [Params.constLane, SpecParams.lane, SpecParams.laneWavelength, hp, h,
    indexAt_nondispersive hsb, indexAt_nondispersive hcb]

/-! ### Fluorescence on a finite set of wavelength cells -/

section Fluorescence

variable {ι : Type*} [Fintype ι]

/-- Outgoing radiance in cell `j` of a fluorescent diffuse lobe. `a` is the absorbed fraction,
`ρ` the reflectance, `L` the incident radiance, `E` the emission shape (unit sum) and `Φ` the
yield:
`ρ_j (1 - a_j) L_j + Φ E_j Σ_i a_i ρ_i L_i`. -/
noncomputable def fluorOut (a ρ L E : ι → ℝ) (Φ : ℝ) (j : ι) : ℝ :=
  ρ j * (1 - a j) * L j + Φ * E j * ∑ i, a i * ρ i * L i

theorem fluorOut_sum (a ρ L E : ι → ℝ) (Φ : ℝ) (hE1 : ∑ j, E j = 1) :
    ∑ j, fluorOut a ρ L E Φ j =
      ∑ j, ρ j * L j - (1 - Φ) * ∑ j, a j * ρ j * L j := by
  unfold fluorOut
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j, Φ * E j * (∑ i, a i * ρ i * L i) = Φ * ∑ i, a i * ρ i * L i := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hE1, mul_one]
  have h2 : ∑ j, ρ j * (1 - a j) * L j = ∑ j, ρ j * L j - ∑ j, a j * ρ j * L j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

/-- **Fluorescence does not create energy.** With reflectance and absorbed fraction in [0,1],
non-negative incident radiance, a unit-sum emission shape and yield in [0,1], the total outgoing
radiance is at most the reflected radiance of the non-fluorescent material, which is at most the
incident radiance. -/
theorem fluor_total_energy (a ρ L E : ι → ℝ) (Φ : ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hL : ∀ i, 0 ≤ L i) (hE1 : ∑ j, E j = 1)
    (hΦ : 0 ≤ Φ ∧ Φ ≤ 1) :
    ∑ j, fluorOut a ρ L E Φ j ≤ ∑ j, ρ j * L j ∧ ∑ j, ρ j * L j ≤ ∑ j, L j := by
  constructor
  · rw [fluorOut_sum a ρ L E Φ hE1]
    have h : 0 ≤ ∑ j, a j * ρ j * L j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (ha j).1 (hρ j).1) (hL j)
    nlinarith [mul_nonneg (sub_nonneg.2 hΦ.2) h]
  · exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hL j) (hρ j).2

theorem fluorOut_nonneg (a ρ L E : ι → ℝ) (Φ : ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hL : ∀ i, 0 ≤ L i) (hE : ∀ i, 0 ≤ E i) (hΦ : 0 ≤ Φ) (j : ι) :
    0 ≤ fluorOut a ρ L E Φ j := by
  unfold fluorOut
  have h : 0 ≤ ∑ i, a i * ρ i * L i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (ha i).1 (hρ i).1) (hL i)
  have h1 : 0 ≤ ρ j * (1 - a j) * L j :=
    mul_nonneg (mul_nonneg (hρ j).1 (sub_nonneg.2 (ha j).2)) (hL j)
  have h2 : 0 ≤ Φ * E j * ∑ i, a i * ρ i * L i := mul_nonneg (mul_nonneg hΦ (hE j)) h
  exact add_nonneg h1 h2

/-- With yield 0 the per-wavelength bound of the non-fluorescent model holds. -/
theorem fluorOut_noYield_le (a ρ L E : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hL : ∀ i, 0 ≤ L i) (j : ι) :
    fluorOut a ρ L E 0 j ≤ L j := by
  unfold fluorOut
  have h : ρ j * (1 - a j) ≤ 1 := by
    nlinarith [(hρ j).1, (hρ j).2, (ha j).1, (ha j).2, mul_nonneg (hρ j).1 (ha j).1]
  have := mul_le_of_le_one_left (hL j) h
  simpa using this

/-- With positive yield the per-wavelength bound fails: a unit line at cell 0 is re-emitted
entirely at cell 1, where there was no incident radiance. -/
theorem fluor_pointwise_bound_fails :
    fluorOut (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1) ![1, 0] ![0, 1] 1 1 = 1 ∧
      (![1, 0] : Fin 2 → ℝ) 1 = 0 := by
  constructor
  · simp [fluorOut, Fin.sum_univ_two]
  · simp

/-- The wavelength-changing kernel integrates to yield times the absorbed value. -/
theorem fluorKernel_sum (E : ι → ℝ) (hE1 : ∑ j, E j = 1) (Φ aD : ℝ) :
    ∑ j, Φ * E j * aD = Φ * aD := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, hE1, mul_one]

end Fluorescence

end MtlxSpec.LightBsdfSpectral
