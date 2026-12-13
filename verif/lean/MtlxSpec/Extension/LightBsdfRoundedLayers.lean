import MtlxSpec.Extension.LightBsdfEnclosedUpper

/-! EXT-SUPPORT: EXT-003 — layer coefficients in binary32 with inward rounding.

The albedo of the surface is a sum of lobe energies with coefficients in `[0,1]`. Each rounded
coefficient lies below its exact value, so rounding in the layer arithmetic cannot create
energy. Lobe energies (including the Lambert albedo products) stay exact. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real MeasureTheory MtlxSpec.Transport

/-- SPEC: MaterialX.PBRSpec.md L375-389
The largest binary32 value not above `q`, floored at zero. -/
def inwardUnit32 (q : ℚ) : ℚ :=
  let bits := (roundRat q).bits
  if value bits ≤ q then max 0 (value bits)
  else match around bits with
    | some enclosure => max 0 (value enclosure.lower)
    | none => 0

theorem inwardUnit32_nonneg (q : ℚ) : 0 ≤ inwardUnit32 q := by
  unfold inwardUnit32
  dsimp only
  split
  · exact le_max_left _ _
  · split
    · exact le_max_left _ _
    · exact le_rfl

theorem inwardUnit32_le (q : ℚ) : inwardUnit32 q ≤ max 0 q := by
  unfold inwardUnit32
  dsimp only
  split
  · exact max_le_max le_rfl (by assumption)
  · split
    · rename_i e he
      have h := (around_roundRat_sound q false e he).2.1
      exact max_le_max le_rfl (by exact_mod_cast h)
    · exact le_max_left _ _

/-- A rounded coefficient that is nonnegative and not above its exact value. -/
def Below (a : ℚ) (b : ℝ) : Prop := 0 ≤ a ∧ (a:ℝ) ≤ b

theorem Below.nonneg {a : ℚ} {b : ℝ} (h : Below a b) : 0 ≤ b :=
  (show (0:ℝ) ≤ a by exact_mod_cast h.1).trans h.2

theorem Below.round {a : ℚ} {b : ℝ} (ha : (a:ℝ) ≤ b) (hb : 0 ≤ b) :
    Below (inwardUnit32 a) b := by
  refine ⟨inwardUnit32_nonneg a, ?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr (inwardUnit32_le a)
  push_cast [Rat.cast_max] at h
  exact h.trans (max_le hb ha)

theorem Below.mul {a c : ℚ} {b d : ℝ} (h : Below a b) (k : Below c d) :
    Below (inwardUnit32 (a * c)) (b * d) := by
  refine Below.round ?_ (mul_nonneg h.nonneg k.nonneg)
  push_cast
  exact mul_le_mul h.2 k.2 (by exact_mod_cast k.1) h.nonneg

/-- A clamped input is used as it is. -/
theorem Below.input (w : ℚ) : Below (clamp01Q w) (clamp01 w) :=
  ⟨le_max_left _ _, (clamp01Q_cast w).le⟩

/-- `1 - x` rounded down, from an upper bound of `x`. -/
theorem Below.complement {u : ℚ} {x : ℝ} (h : min 1 x ≤ u) :
    Below (inwardUnit32 (1 - u)) (max 0 (1 - x)) := by
  refine Below.round ?_ (le_max_left _ _)
  push_cast
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx] at h
    exact le_trans (by linarith) (le_max_right _ _)
  · rw [min_eq_left hx] at h
    exact le_trans (by linarith) (le_max_left _ _)

/-- A product rounded up is an upper bound where it matters. -/
theorem upper_product {a b : ℚ} {x y : ℝ} (hx : x ≤ a) (hy : y ≤ b) (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    min 1 (x * y) ≤ (outwardUnit32 (a * b) : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (min_le_outwardUnit32 (a * b))
  push_cast [Rat.cast_min] at h
  exact (min_le_min le_rfl (mul_le_mul hx hy y0 (x0.trans hx))).trans h

/-- Coefficients of the lobe energies. The coat lobe's own weight needs no arithmetic. -/
structure Layers (α : Type*) where
  coat : α
  spec : α
  diffuse : α
  sss : α
  glass : α
  glassComp : α
  metal : α
  metalComp : α

/-- The energies of the lobes, without their layer coefficients. -/
structure LobeEnergies where
  coat : ℝ
  spec : ℝ
  diffuse : ℝ
  sss : ℝ
  glass : ℝ
  glassComp : ℝ
  metal : ℝ
  metalComp : ℝ

def LobeEnergies.Nonneg (E : LobeEnergies) : Prop :=
  0 ≤ E.coat ∧ 0 ≤ E.spec ∧ 0 ≤ E.diffuse ∧ 0 ≤ E.sss ∧ 0 ≤ E.glass ∧ 0 ≤ E.glassComp ∧
    0 ≤ E.metal ∧ 0 ≤ E.metalComp

def LobeEnergies.total (E : LobeEnergies) (c : Layers ℝ) : ℝ :=
  c.coat * E.coat + c.spec * E.spec + c.diffuse * E.diffuse + c.sss * E.sss +
    c.glass * E.glass + c.glassComp * E.glassComp + c.metal * E.metal + c.metalComp * E.metalComp

noncomputable def Layers.real (c : Layers ℚ) : Layers ℝ :=
  ⟨c.coat, c.spec, c.diffuse, c.sss, c.glass, c.glassComp, c.metal, c.metalComp⟩

/-- SPEC: MaterialX.PBRSpec.md L1111-1165
Exact coefficients, given the three albedo bounds. -/
noncomputable def exactLayers (p : Params) (uc us uw : ℝ) (i : Fin 3) : Layers ℝ :=
  let T := coatTint p.coat_weight (p.coat_color i) * max 0 (1 - clamp01 p.coat_weight * uc)
  let m := clamp01 p.base_metalness
  let t := clamp01 p.transmission_weight
  let s := clamp01 p.subsurface_weight
  let spec := T * (1 - m) * (1 - t)
  let pass := spec * max 0 (1 - us)
  let glass := T * (1 - m) * t
  ⟨clamp01 p.coat_weight, spec, pass * (1 - s), pass * s, glass, glass * max 0 (1 - uw),
    T * m, T * m * max 0 (1 - uw)⟩

/-- SPEC: MaterialX.PBRSpec.md L1111-1165
The same in binary32. Factors passed down are rounded inward, subtracted bounds outward. -/
def roundedLayers (q : ParamsQ) (uc us uw : ℚ) (i : Fin 3) : Layers ℚ :=
  let w := clamp01Q q.coat_weight
  let tint := inwardUnit32 (1 - outwardUnit32 (w * outwardUnit32 (1 - clamp01Q (q.coat_color i))))
  let T := inwardUnit32 (tint * inwardUnit32 (1 - outwardUnit32 (w * uc)))
  let m := clamp01Q q.base_metalness
  let t := clamp01Q q.transmission_weight
  let s := clamp01Q q.subsurface_weight
  let dielectric := inwardUnit32 (T * inwardUnit32 (1 - m))
  let spec := inwardUnit32 (dielectric * inwardUnit32 (1 - t))
  let pass := inwardUnit32 (spec * inwardUnit32 (1 - us))
  let glass := inwardUnit32 (dielectric * t)
  let metal := inwardUnit32 (T * m)
  ⟨w, spec, inwardUnit32 (pass * inwardUnit32 (1 - s)), inwardUnit32 (pass * s), glass,
    inwardUnit32 (glass * inwardUnit32 (1 - uw)), metal,
    inwardUnit32 (metal * inwardUnit32 (1 - uw))⟩

theorem roundedLayers_total (q : ParamsQ) (qc qs qw : ℚ) (uc us uw : ℝ) (i : Fin 3)
    (hc : uc ≤ qc) (hs : us ≤ qs) (hw : uw ≤ qw) (c0 : 0 ≤ uc)
    (E : LobeEnergies) (hE : E.Nonneg) :
    0 ≤ E.total (roundedLayers q qc qs qw i).real ∧
      E.total (roundedLayers q qc qs qw i).real ≤ E.total (exactLayers q.toReal uc us uw i) := by
  have one : ∀ x : ℚ, Below (inwardUnit32 (1 - clamp01Q x)) (1 - clamp01 x) := by
    intro x
    have h := Below.complement (u := clamp01Q x) (x := clamp01 x)
      (by rw [clamp01Q_cast]; exact min_le_right _ _)
    rwa [max_eq_right (sub_nonneg.2 (clamp01_le_one _))] at h
  have cast_le : ∀ (x : ℚ) (y : ℝ), y ≤ x → min 1 y ≤ (x:ℝ) := fun _ _ h =>
    (min_le_right _ _).trans h
  have hw0 := clamp01_nonneg (q.coat_weight : ℝ)
  have hcol := clamp01_le_one (q.coat_color i : ℝ)
  have compl : (1:ℝ) - clamp01 (q.coat_color i) ≤
      (outwardUnit32 (1 - clamp01Q (q.coat_color i)) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (min_le_outwardUnit32 (1 - clamp01Q (q.coat_color i)))
    push_cast [Rat.cast_min, clamp01Q_cast] at h
    rwa [min_eq_right (by linarith [clamp01_nonneg (q.coat_color i : ℝ)])] at h
  have tint : Below (inwardUnit32 (1 - outwardUnit32 (clamp01Q q.coat_weight *
      outwardUnit32 (1 - clamp01Q (q.coat_color i)))))
      (coatTint q.coat_weight (q.coat_color i)) := by
    have h := Below.complement (upper_product (a := clamp01Q q.coat_weight)
      (clamp01Q_cast _).ge compl hw0 (sub_nonneg.2 hcol))
    have u := coatTint_unit (q.coat_weight : ℝ) (q.coat_color i)
    unfold coatTint at u ⊢
    rwa [max_eq_right u.1] at h
  have thr := Below.complement (upper_product (a := clamp01Q q.coat_weight)
    (clamp01Q_cast _).ge hc hw0 c0)
  have T := tint.mul thr
  have m := Below.input q.base_metalness
  have t := Below.input q.transmission_weight
  have s := Below.input q.subsurface_weight
  have dielectric := T.mul (one q.base_metalness)
  have spec := dielectric.mul (one q.transmission_weight)
  have pass := spec.mul (Below.complement (cast_le _ _ hs))
  have diffuse := pass.mul (one q.subsurface_weight)
  have sss := pass.mul s
  have glass := dielectric.mul t
  have white := Below.complement (cast_le _ _ hw)
  have glassComp := glass.mul white
  have metal := T.mul m
  have metalComp := metal.mul white
  have coat := Below.input q.coat_weight
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hE
  have nn : ∀ {a : ℚ} {b e : ℝ}, Below a b → 0 ≤ e → 0 ≤ (a:ℝ) * e := fun h he =>
    mul_nonneg (by exact_mod_cast h.1) he
  have le : ∀ {a : ℚ} {b e : ℝ}, Below a b → 0 ≤ e → (a:ℝ) * e ≤ b * e := fun h he =>
    mul_le_mul_of_nonneg_right h.2 he
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (nn coat e1) (nn spec e2)) (nn diffuse e3)) (nn sss e4)) (nn glass e5))
      (nn glassComp e6)) (nn metal e7)) (nn metalComp e8)
  · exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (le coat e1) (le spec e2)) (le diffuse e3)) (le sss e4)) (le glass e5))
      (le glassComp e6)) (le metal e7)) (le metalComp e8)

/-- The lobes of `surfaceWithGlass`, separated from their coefficients. -/
noncomputable def lobeEnergies (W : ThinWall) (p : Params) (thick : EnergyLobe capInputMeasure)
    (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) : LobeEnergies :=
  let α := alphaOf p.specular_roughness
  let hf0s := mul_unit (clamp01_nonneg p.specular_weight) (clamp01_le_one _)
    (f0Of_unit p.specular_ior).1 (f0Of_unit p.specular_ior).2
  let hρ := mul_unit (clamp01_nonneg p.base_weight) (clamp01_le_one _)
    (clamp01_nonneg (p.base_color i)) (clamp01_le_one _)
  { coat := (ggx (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo (alphaOf_pos _) (f0Of_unit _).1
      (f0Of_unit _).2 ho0 ho1).energy
    spec := (ggx α (clamp01 p.specular_weight * f0Of p.specular_ior) θo (alphaOf_pos _) hf0s.1
      hf0s.2 ho0 ho1).energy
    diffuse := (lambert (clamp01 p.base_weight * clamp01 (p.base_color i)) θo hρ.1 hρ.2
      ho0 ho1).energy
    sss := (lambert (clamp01 (p.subsurface_color i)) θo (clamp01_nonneg _) (clamp01_le_one _)
      ho0 ho1).energy
    glass := if p.geometry_thin_walled then (thinGlass W α θo ho0 ho1).energy else thick.energy
    glassComp := if p.geometry_thin_walled then
        (lambert (W.back + (1 - W.back) * clamp01 (p.transmission_color i)) θo
          (add_nonneg W.back_unit.1 (mul_nonneg (sub_nonneg.2 W.back_unit.2) (clamp01_nonneg _)))
          (by
            have := mul_le_of_le_one_right (sub_nonneg.2 W.back_unit.2)
              (clamp01_le_one (p.transmission_color i))
            linarith) ho0 ho1).energy
      else 0
    metal := (ggx α (clamp01 (p.base_color i)) θo (alphaOf_pos _) (clamp01_nonneg _)
      (clamp01_le_one _) ho0 ho1).energy
    metalComp := (lambert (clamp01 (p.base_color i)) θo (clamp01_nonneg _) (clamp01_le_one _)
      ho0 ho1).energy }

theorem lobeEnergies_nonneg (W : ThinWall) (p : Params) (thick : EnergyLobe capInputMeasure)
    (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    (lobeEnergies W p thick θo ho0 ho1 i).Nonneg := by
  unfold LobeEnergies.Nonneg lobeEnergies
  refine ⟨EnergyLobe.energy_nonneg _, EnergyLobe.energy_nonneg _, EnergyLobe.energy_nonneg _,
    EnergyLobe.energy_nonneg _, ?_, ?_, EnergyLobe.energy_nonneg _, EnergyLobe.energy_nonneg _⟩
  · dsimp only; split <;> exact EnergyLobe.energy_nonneg _
  · dsimp only; split
    · exact EnergyLobe.energy_nonneg _
    · exact le_rfl

theorem surfaceWithGlass_energy (U : SplitSumUpper) (W : ThinWall) (p : Params)
    (thick : EnergyLobe capInputMeasure) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    (surfaceWithGlass U W p thick θo ho0 ho1 i).energy =
      (lobeEnergies W p thick θo ho0 ho1 i).total (exactLayers p
        (U.upper (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo)
        (U.upper (alphaOf p.specular_roughness)
          (clamp01 p.specular_weight * f0Of p.specular_ior) θo)
        (U.upperA (alphaOf p.specular_roughness) θo) i) := by
  unfold surfaceWithGlass
  dsimp (config := { zeta := true, zetaHave := true }) only
  refine (EnergyLobe.boundLayer_energy _ _ _ (coatLobe_energy_le U p θo ho0 ho1)).trans ?_
  cases hthin : p.geometry_thin_walled <;>
    simp only [EnergyLobe.boundLayer_energy, EnergyLobe.mix_energy, EnergyLobe.scale_energy,
      EnergyLobe.inl_energy, EnergyLobe.inr_energy, LobeEnergies.total, lobeEnergies, coatLobe,
      exactLayers, hthin, ite_true, ite_false, Bool.false_eq_true] <;>
    ring

/-- With layer coefficients computed in binary32 from any upper words of the three bounds, the
albedo stays in `[0,1]`. -/
theorem roundedLayers_energy (U : SplitSumUpper) (W : ThinWall) (q : ParamsQ)
    (thick : EnergyLobe capInputMeasure) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3)
    (qc qs qw : ℚ)
    (hc : U.upper (alphaOf q.coat_roughness) (f0Of q.coat_ior) θo ≤ qc)
    (hs : U.upper (alphaOf q.specular_roughness)
      (clamp01 q.specular_weight * f0Of q.specular_ior) θo ≤ qs)
    (hw : U.upperA (alphaOf q.specular_roughness) θo ≤ qw) :
    let E := lobeEnergies W q.toReal thick θo ho0 ho1 i
    0 ≤ E.total (roundedLayers q qc qs qw i).real ∧
      E.total (roundedLayers q qc qs qw i).real ≤ 1 := by
  dsimp only
  have c0 : 0 ≤ U.upper (alphaOf q.coat_roughness) (f0Of q.coat_ior) θo :=
    (EnergyLobe.energy_nonneg _).trans (U.sound _ _ θo (alphaOf_pos _) (f0Of_unit _).1
      (f0Of_unit _).2 ho0 ho1)
  have h := roundedLayers_total q qc qs qw _ _ _ i hc hs hw c0 _
    (lobeEnergies_nonneg W q.toReal thick θo ho0 ho1 i)
  refine ⟨h.1, h.2.trans ?_⟩
  have e := surfaceWithGlass_energy U W q.toReal thick θo ho0 ho1 i
  exact e ▸ EnergyLobe.energy_le_one _

/-! ### From prepared inputs to the albedo -/

/-- Binary32 preparation, enclosed reflection bounds and inward-rounded layer coefficients:
the albedo stays in `[0,1]` under the reflection certificates. -/
theorem preparedLayers_energy (cert : ReflBoundCertificates) (W : ThinWall) (q : ParamsQ)
    (thick : EnergyLobe capInputMeasure) (θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3)
    {x y z : ℚ} (h : ViewInput x y z)
    (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    let M := viewAxis x y z
    let E := lobeEnergies W q.toReal thick θ ht ht1 i
    let c := roundedLayers q
      (enclosedAlbedoUpper32 (alphaAxis q.coat_roughness) (coatF0Axis q.coat_ior) M)
      (enclosedAlbedoUpper32 (alphaAxis q.specular_roughness)
        (specularF0Axis q.specular_weight q.specular_ior) M)
      (correctedWhiteUpper32 (alphaAxis q.specular_roughness).lo M.lo) i
    0 ≤ E.total c.real ∧ E.total c.real ≤ 1 := by
  obtain ⟨uc, ac, fc, mc⟩ := prepared_coat q.coat_roughness q.coat_ior h θ hθ
  obtain ⟨us, as, fs, ms⟩ := prepared_specular q.specular_roughness q.specular_weight
    q.specular_ior h θ hθ
  refine roundedLayers_energy (certifiedUpper cert) W q thick θ ht ht1 i _ _ _ ?_ ?_ ?_
  · rw [certifiedUpper_upper]
    exact albedoUpper_le_enclosed _ _ _ uc _ _ _ ac fc mc
  · rw [certifiedUpper_upper]
    exact albedoUpper_le_enclosed _ _ _ us _ _ _ as fs ms
  · rw [certifiedUpper_upperA]
    exact whiteUpper_le_enclosed _ _ us.1 us.2.1 us.2.2.2.2.1 _ _ as ms

end MtlxSpec.LightBsdf
