import MtlxSpec.Extension.LightBsdfRoundedLayers
import MtlxSpec.Extension.LightBsdfAlbedo

/-! EXT-SUPPORT: EXT-003 — binary32 enclosure endpoints and lobe albedo products. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real MeasureTheory MtlxSpec.Transport

/-! ### Endpoints as directed-rounded words -/

/-- A finite binary32 value. -/
def Word32 (q : ℚ) : Prop := ∃ b : Bits, exponent b < 255 ∧ value b = q

private theorem word_zero : Word32 0 := ⟨0, by decide, by decide +kernel⟩
private theorem word_one : Word32 1 := ⟨0x3f800000, by decide, by decide +kernel⟩
private theorem word_floor : Word32 (1/64) := ⟨0x3c800000, by decide, by decide +kernel⟩

private theorem word_max {a b : ℚ} (ha : Word32 a) (hb : Word32 b) : Word32 (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

private theorem word_min {a b : ℚ} (ha : Word32 a) (hb : Word32 b) : Word32 (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem inwardUnit32_word (q : ℚ) (hq : |q| < 2) : Word32 (inwardUnit32 q) := by
  have hf := roundRat_finite_of_small q hq
  unfold inwardUnit32
  dsimp only
  split
  · exact word_max word_zero ⟨_, hf, rfl⟩
  · split
    · rename_i e he
      exact word_max word_zero ⟨_, (around_roundRat_sound q false e he).1.1, rfl⟩
    · exact word_zero

theorem outwardUnit32_word (q : ℚ) (hq : |q| < 2) : Word32 (outwardUnit32 q) := by
  have hf := roundRat_finite_of_small q hq
  unfold outwardUnit32
  dsimp only
  split
  · exact word_min word_one ⟨_, hf, rfl⟩
  · split
    · rename_i e he
      exact word_min word_one ⟨_, (around_roundRat_sound q false e he).1.2, rfl⟩
    · exact word_one

/-- SPEC: MaterialX.PBRSpec.md L375-389
Round both ends outward and keep them inside `[floor, 1]`. -/
def wordAxis (A : LookupAxis) (floor : ℚ) : LookupAxis where
  value := (max floor (inwardUnit32 A.lo) + min 1 (outwardUnit32 A.hi)) / 2
  radius := max 0 ((min 1 (outwardUnit32 A.hi) - max floor (inwardUnit32 A.lo)) / 2)
  nonneg := le_max_left _ _

theorem wordAxis_spec (A : LookupAxis) (floor : ℚ) (v : ℝ) (hv : A.Covers v)
    (hf : floor ≤ A.lo) (f0 : 0 ≤ floor) (h1 : A.hi ≤ 1) :
    (wordAxis A floor).Covers v ∧ (wordAxis A floor).lo = max floor (inwardUnit32 A.lo) ∧
      (wordAxis A floor).hi = min 1 (outwardUnit32 A.hi) := by
  have lo0 : 0 ≤ A.lo := f0.trans hf
  have l : max floor (inwardUnit32 A.lo) ≤ A.lo :=
    max_le hf ((inwardUnit32_le _).trans_eq (max_eq_right lo0))
  have u : A.hi ≤ min 1 (outwardUnit32 A.hi) :=
    le_min h1 ((le_min h1 le_rfl).trans (min_le_outwardUnit32 _))
  have lr := (Rat.cast_le (K := ℝ)).mpr l
  have ur := (Rat.cast_le (K := ℝ)).mpr u
  have w : max floor (inwardUnit32 A.lo) ≤ min 1 (outwardUnit32 A.hi) := by
    have : (A.lo:ℝ) ≤ A.hi := hv.1.trans hv.2
    exact l.trans ((by exact_mod_cast this : A.lo ≤ A.hi).trans u)
  have hr : max 0 ((min 1 (outwardUnit32 A.hi) - max floor (inwardUnit32 A.lo)) / 2) =
      (min 1 (outwardUnit32 A.hi) - max floor (inwardUnit32 A.lo)) / 2 :=
    max_eq_right (by linarith)
  have elo : (wordAxis A floor).lo = max floor (inwardUnit32 A.lo) := by
    show (wordAxis A floor).value - (wordAxis A floor).radius = _
    simp only [wordAxis, hr]; ring
  have ehi : (wordAxis A floor).hi = min 1 (outwardUnit32 A.hi) := by
    show (wordAxis A floor).value + (wordAxis A floor).radius = _
    simp only [wordAxis, hr]; ring
  refine ⟨?_, elo, ehi⟩
  unfold LookupAxis.Covers
  rw [elo, ehi]
  exact ⟨lr.trans hv.1, hv.2.trans ur⟩

/-- The rounded ends are binary32 values whenever the exact ends are moderate. -/
theorem wordAxis_words (A : LookupAxis) (floor : ℚ) (hw : floor = 0 ∨ floor = 1/64)
    (hl : |A.lo| < 2) (hh : |A.hi| < 2) :
    Word32 (max floor (inwardUnit32 A.lo)) ∧ Word32 (min 1 (outwardUnit32 A.hi)) := by
  refine ⟨word_max ?_ (inwardUnit32_word _ hl), word_min word_one (outwardUnit32_word _ hh)⟩
  rcases hw with h | h <;> rw [h]
  exacts [word_zero, word_floor]

/-- SPEC: MaterialX.PBRSpec.md L375-389
The width term as three upward operations: subtract, multiply by four, add. -/
def wordAlbedoUpper32 (A F M : LookupAxis) : ℚ :=
  outwardUnit32 (max (correctedAlbedoUpper32 A.lo F.lo M.lo)
    (correctedAlbedoUpper32 A.lo F.hi M.lo) +
    outwardUnit32 (4 * outwardUnit32 (M.hi - M.lo)))

theorem albedoUpper_le_word (A F M : LookupAxis) (h : Usable A F M) (α f μ : ℝ)
    (ha : A.Covers α) (hf : F.Covers f) (hm : M.Covers μ) :
    albedoUpper α f μ ≤ wordAlbedoUpper32 A F M := by
  have base := albedoUpper_le_min A F M h α f μ ha hf hm
  have ml := h.2.2.2.2.1
  have mh := h.2.2.2.2.2
  have w0 : 0 ≤ M.hi - M.lo := by
    have : (M.lo:ℝ) ≤ M.hi := hm.1.trans hm.2
    have : M.lo ≤ M.hi := by exact_mod_cast this
    linarith
  set w := M.hi - M.lo with hw
  set m := max (correctedAlbedoUpper32 A.lo F.lo M.lo) (correctedAlbedoUpper32 A.lo F.hi M.lo)
  have d : w ≤ outwardUnit32 w :=
    (le_min (by linarith) le_rfl).trans (min_le_outwardUnit32 w)
  have s : min 1 (4 * w) ≤ outwardUnit32 (4 * outwardUnit32 w) :=
    (min_le_min le_rfl (by linarith)).trans (min_le_outwardUnit32 _)
  have m0 : 0 ≤ m := by
    have : 0 ≤ correctedAlbedoUpper32 A.lo F.lo M.lo := by
      unfold correctedAlbedoUpper32
      split
      · refine le_trans (le_min zero_le_one (add_nonneg ?_ (by norm_num)))
          (min_le_outwardUnit32 _)
        unfold albedoUpper32 cap32
        exact le_min zero_le_one (le_max_of_le_left (le_max_left _ _))
      · exact zero_le_one
    exact le_max_of_le_left this
  have q : min 1 (m + 4 * w) ≤ wordAlbedoUpper32 A F M := by
    refine le_trans ?_ (min_le_outwardUnit32 _)
    refine le_min (min_le_left _ _) ?_
    rcases le_total (4 * w) 1 with c | c
    · rw [min_eq_right c] at s
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_left c] at s
      exact (min_le_left _ _).trans (by linarith)
  have q' := (Rat.cast_le (K := ℝ)).mpr q
  push_cast [Rat.cast_min] at q'
  refine base.trans (le_trans ?_ q')
  unfold m
  push_cast [Rat.cast_max, hw]
  exact le_rfl

/-! ### Lobe albedo products -/

/-- SPEC: MaterialX.PBRSpec.md L375-389
The diffuse albedo `base_weight * base_color`, rounded inward. -/
def diffuseAlbedo32 (w c : ℚ) : ℚ := inwardUnit32 (clamp01Q w * clamp01Q c)

/-- SPEC: MaterialX.PBRSpec.md L375-389
The thin-wall compensation albedo `back + (1 - back) * tint`, rounded inward. -/
def compAlbedo32 (b c : ℚ) : ℚ :=
  inwardUnit32 (b + inwardUnit32 (inwardUnit32 (1 - b) * clamp01Q c))

theorem diffuseAlbedo32_below (w c : ℚ) :
    Below (diffuseAlbedo32 w c) (clamp01 w * clamp01 c) :=
  (Below.input w).mul (Below.input c)

theorem compAlbedo32_below (b c : ℚ) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    Below (compAlbedo32 b c) (b + (1 - b) * clamp01 c) := by
  have compl : Below (inwardUnit32 (1 - b)) (1 - (b:ℝ)) := by
    have h := Below.complement (u := b) (x := (b:ℝ)) (min_le_right _ _)
    have b1' : (b:ℝ) ≤ 1 := by exact_mod_cast b1
    rwa [max_eq_right (sub_nonneg.2 b1')] at h
  have p := compl.mul (Below.input c)
  have b0' : (0:ℝ) ≤ b := by exact_mod_cast b0
  refine Below.round ?_ (add_nonneg b0' p.nonneg)
  push_cast
  linarith [p.2]

/-- Lowering nonnegative lobe energies cannot raise the sum. -/
theorem total_mono (E F : LobeEnergies) (c : Layers ℚ) (hc : ∀ x ∈ [c.coat, c.spec, c.diffuse,
      c.sss, c.glass, c.glassComp, c.metal, c.metalComp], 0 ≤ x)
    (h1 : F.coat = E.coat) (h2 : F.spec = E.spec) (h3 : F.diffuse ≤ E.diffuse)
    (h4 : F.sss = E.sss) (h5 : F.glass = E.glass) (h6 : F.glassComp ≤ E.glassComp)
    (h7 : F.metal = E.metal) (h8 : F.metalComp = E.metalComp) :
    F.total c.real ≤ E.total c.real := by
  have d : (0:ℝ) ≤ c.diffuse := by exact_mod_cast hc c.diffuse (by simp)
  have g : (0:ℝ) ≤ c.glassComp := by exact_mod_cast hc c.glassComp (by simp)
  unfold LobeEnergies.total Layers.real
  rw [h1, h2, h4, h5, h7, h8]
  dsimp only
  linarith [mul_le_mul_of_nonneg_left h3 d, mul_le_mul_of_nonneg_left h6 g]

theorem lobeEnergies_diffuse (W : ThinWall) (q : ParamsQ) (thick : EnergyLobe capInputMeasure)
    (θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3) :
    (diffuseAlbedo32 q.base_weight (q.base_color i) : ℝ) ≤
      (lobeEnergies W q.toReal thick θ ht ht1 i).diffuse := by
  unfold lobeEnergies
  dsimp only
  rw [lambert_energy]
  exact (diffuseAlbedo32_below _ _).2

theorem lobeEnergies_glassComp (W : ThinWall) (q : ParamsQ) (thick : EnergyLobe capInputMeasure)
    (θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3) (hthin : q.geometry_thin_walled = true)
    (b : ℚ) (hb : W.back = b) :
    (compAlbedo32 b (q.transmission_color i) : ℝ) ≤
      (lobeEnergies W q.toReal thick θ ht ht1 i).glassComp := by
  have b0 : 0 ≤ b := by exact_mod_cast hb ▸ W.back_unit.1
  have b1 : b ≤ 1 := by exact_mod_cast hb ▸ W.back_unit.2
  have e : q.toReal.geometry_thin_walled = true := hthin
  unfold lobeEnergies
  dsimp only
  rw [e, if_pos rfl, lambert_energy, hb]
  exact (compAlbedo32_below b _ b0 b1).2

/-! ### From prepared inputs, with word endpoints -/

private theorem usable_word (A F M : LookupAxis) (h : Usable A F M) {a f m : ℝ}
    (ha : A.Covers a) (hf : F.Covers f) (hm : M.Covers m) :
    Usable (wordAxis A (1/64)) (wordAxis F 0) (wordAxis M 0) ∧
      (wordAxis A (1/64)).Covers a ∧ (wordAxis F 0).Covers f ∧ (wordAxis M 0).Covers m := by
  obtain ⟨al, ah, fl, fh, ml, mh⟩ := h
  have x := wordAxis_spec A (1/64) a ha al (by norm_num) ah
  have y := wordAxis_spec F 0 f hf fl le_rfl fh
  have z := wordAxis_spec M 0 m hm ml le_rfl mh
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, x.1, y.1, z.1⟩
  · rw [x.2.1]; exact le_max_left _ _
  · rw [x.2.2]; exact min_le_left _ _
  · rw [y.2.1]; exact le_max_left _ _
  · rw [y.2.2]; exact min_le_left _ _
  · rw [z.2.1]; exact le_max_left _ _
  · rw [z.2.2]; exact min_le_left _ _

/-- `preparedLayers_energy` with every evaluation point rounded to a binary32 value. -/
theorem preparedWords_energy (cert : ReflBoundCertificates) (W : ThinWall) (q : ParamsQ)
    (thick : EnergyLobe capInputMeasure) (θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (i : Fin 3)
    {x y z : ℚ} (h : ViewInput x y z)
    (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    let M := wordAxis (viewAxis x y z) 0
    let E := lobeEnergies W q.toReal thick θ ht ht1 i
    let c := roundedLayers q
      (wordAlbedoUpper32 (wordAxis (alphaAxis q.coat_roughness) (1/64))
        (wordAxis (coatF0Axis q.coat_ior) 0) M)
      (wordAlbedoUpper32 (wordAxis (alphaAxis q.specular_roughness) (1/64))
        (wordAxis (specularF0Axis q.specular_weight q.specular_ior) 0) M)
      (correctedWhiteUpper32 (wordAxis (alphaAxis q.specular_roughness) (1/64)).lo M.lo) i
    0 ≤ E.total c.real ∧ E.total c.real ≤ 1 := by
  obtain ⟨uc, ac, fc, mc⟩ := prepared_coat q.coat_roughness q.coat_ior h θ hθ
  obtain ⟨us, as, fs, ms⟩ := prepared_specular q.specular_roughness q.specular_weight
    q.specular_ior h θ hθ
  obtain ⟨wc, ac', fc', mc'⟩ := usable_word _ _ _ uc ac fc mc
  obtain ⟨ws, as', fs', ms'⟩ := usable_word _ _ _ us as fs ms
  refine roundedLayers_energy (certifiedUpper cert) W q thick θ ht ht1 i _ _ _ ?_ ?_ ?_
  · rw [certifiedUpper_upper]
    exact albedoUpper_le_word _ _ _ wc _ _ _ ac' fc' mc'
  · rw [certifiedUpper_upper]
    exact albedoUpper_le_word _ _ _ ws _ _ _ as' fs' ms'
  · rw [certifiedUpper_upperA]
    exact whiteUpper_le_enclosed _ _ ws.1 ws.2.1 ws.2.2.2.2.1 _ _ as' ms'

end MtlxSpec.LightBsdf
