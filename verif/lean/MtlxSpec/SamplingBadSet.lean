import MtlxSpec.IdealHalfCell
import MtlxSpec.Binary32Range
import MtlxSpec.VndfPartition
import MtlxSpec.LobeErrorQuad

/-
# Certified bad-set classification for the sampling estimator

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md` (bad-set mass `β`).

For a UV rectangle, the imported `certifyIdealVndfHalfCell` encloses the microfacet
half vector at every point of the rectangle.  Multiplying the enclosure by the exact
view components gives an enclosure of the incidence `oh = wo · h`.  If its upper end
is below `1/2` the whole rectangle lies in the bad set `oh < 1/2`; if its lower end is
at least `1/2` the whole rectangle is good; otherwise it is unknown.  This is a
sound pointwise classifier; the mass bound it feeds is assembled with `checkUvPartition`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport MeasureTheory Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

inductive SamplingOhClass where
  | good | bad | unknown
  deriving Repr, DecidableEq

structure SamplingOhBoxCertificate where
  half : IdealVndfHalfCellCertificate
  oh : Enclosure
  cls : SamplingOhClass

/-- The sampling bad-set cutoff. -/
abbrev ohCutoff : Rat := 1 / 2

/-- Classify an incidence enclosure against the cutoff `1/2`. -/
def samplingOhClass (e : Enclosure) : SamplingOhClass :=
  if value e.upper < ohCutoff then .bad
  else if ohCutoff ≤ value e.lower then .good
  else .unknown

/-- Certify the incidence class of a UV rectangle for the sampling bad set `oh < 1/2`. -/
def certifySamplingOhBox (ax ay : Bits) (view : BitVec3) (a b c d : Rat) :
    Option SamplingOhBoxCertificate := do
  let h ← certifyIdealVndfHalfCell ax ay view a b c d
  let hb := idealHalfCellBox h.half
  let vx ← rangePoint view.x
  let vy ← rangePoint view.y
  let vz ← rangePoint view.z
  let ex ← rangeMul vx (hb 0)
  let ey ← rangeMul vy (hb 1)
  let ez ← rangeMul vz (hb 2)
  let e1 ← rangeAdd ex ey
  let e2 ← rangeAdd e1 ez
  some ⟨h, e2, samplingOhClass e2⟩

/-- A `bad` classification certifies that the upper incidence bound is below the cutoff. -/
theorem samplingOhClass_bad (e : Enclosure) (h : samplingOhClass e = .bad) :
    value e.upper < ohCutoff := by
  by_contra hn
  simp [ohCutoff] at hn
  unfold samplingOhClass at h
  split_ifs at h <;> simp_all <;> linarith

/-- A `good` classification certifies that the lower incidence bound reaches the cutoff. -/
theorem samplingOhClass_good (e : Enclosure) (h : samplingOhClass e = .good) :
    ohCutoff ≤ value e.lower := by
  by_contra hn
  simp [ohCutoff] at hn
  unfold samplingOhClass at h
  split_ifs at h <;> simp_all <;> linarith

/-- The incidence enclosure is sound, and the certified class agrees with it. -/
theorem certifySamplingOhBox_sound (ax ay : Bits) (view : BitVec3) (a b c d : Rat)
    (out : SamplingOhBoxCertificate)
    (h : certifySamplingOhBox ax ay view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    let oh := dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v)
    out.oh.Contains oh ∧
    (out.cls = .bad → oh < (1 / 2 : ℝ)) ∧
    (out.cls = .good → (1 / 2 : ℝ) ≤ oh) := by
  unfold certifySamplingOhBox at h
  obtain ⟨half, hhalf, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vx, hvx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vy, hvy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vz, hvz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ex, hex, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ey, hey, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ez, hez, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨e1, he1, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨e2, he2, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  dsimp only [samplingOhClass] at hhalf hvx hvy hvz hex hey hez he1 he2 ⊢
  -- the half-vector enclosure is sound
  have hbx := certifyIdealVndfHalfCell_sound ax ay view a b c d half hhalf u v hu hv
  -- enclosures of the exact view components
  have hvxs := rangePoint_sound view.x vx hvx
  have hvys := rangePoint_sound view.y vy hvy
  have hvzs := rangePoint_sound view.z vz hvz
  let hw := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  -- sum the three products
  have hexs := rangeMul_sound vx (idealHalfCellBox half.half 0) ex
    (value view.x : ℝ) (hw 0) hvxs.2 (hbx 0) hex
  have heys := rangeMul_sound vy (idealHalfCellBox half.half 1) ey
    (value view.y : ℝ) (hw 1) hvys.2 (hbx 1) hey
  have hezs := rangeMul_sound vz (idealHalfCellBox half.half 2) ez
    (value view.z : ℝ) (hw 2) hvzs.2 (hbx 2) hez
  have he1s := rangeAdd_sound ex ey e1 _ _ hexs heys he1
  have he2s := rangeAdd_sound e1 ez e2 _ _ he1s hezs he2
  have hsum : e2.Contains ((value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 +
      (value view.z : ℝ) * hw 2) := by
    change e2.Contains ((value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 +
      (value view.z : ℝ) * hw 2)
    exact he2s
  have hdot : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) =
      (value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 + (value view.z : ℝ) * hw 2 := by
    dsimp [hw]
    simp [dot, BitVec3.realVector, add_assoc]
  constructor
  · change e2.Contains (dot view.realVector hw)
    rwa [hdot]
  constructor
  · intro hcls
    change samplingOhClass e2 = .bad at hcls
    have hupRat := samplingOhClass_bad e2 hcls
    have hup : (value e2.upper : ℝ) < (1 / 2 : ℝ) := by
      have htmp := (Rat.cast_lt (K := ℝ)).mpr (by simpa [ohCutoff] using hupRat)
      norm_num at htmp ⊢
      exact htmp
    rw [hdot]
    exact lt_of_le_of_lt hsum.2.2 hup
  · intro hcls
    change samplingOhClass e2 = .good at hcls
    have hloRat := samplingOhClass_good e2 hcls
    have hlo : (1 / 2 : ℝ) ≤ (value e2.lower : ℝ) := by
      have htmp := (Rat.cast_le (K := ℝ)).mpr (by simpa [ohCutoff] using hloRat)
      norm_num at htmp ⊢
      exact htmp
    rw [hdot]
    exact le_trans hlo hsum.2.1

/-- The bad-set indicator leaf, bounded on each rectangle by the certified incidence class.
    A rectangle whose half-vector certification fails receives the sound fallback `[0,1]`. -/
def samplingBadLeaf (ax ay : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds :=
  match certifySamplingOhBox ax ay view a b c d with
  | none => some ⟨0, 1⟩
  | some cert => some (match cert.cls with
      | .bad => ⟨1, 1⟩
      | .good => ⟨0, 0⟩
      | .unknown => ⟨0, 1⟩)

theorem samplingBadLeaf_sound (ax ay : Bits) (view : BitVec3) (a b c d : Rat)
    (r : IntegralBounds) (h : samplingBadLeaf ax ay view a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ =>
        if dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) < (1 / 2 : ℝ)
        then (1 : ℝ) else 0) a b c d r := by
  unfold samplingBadLeaf at h
  cases hco : certifySamplingOhBox ax ay view a b c d with
  | none =>
      simp [hco] at h
      subst r
      intro u hu v hv
      by_cases hlt : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (2 : ℝ)⁻¹
      · simp [hlt, IntegralBounds.Contains]
      · simp [hlt, IntegralBounds.Contains]
  | some cert =>
      simp [hco] at h
      subst r
      intro u hu v hv
      have hs := certifySamplingOhBox_sound ax ay view a b c d cert hco u v hu hv
      dsimp only at hs
      rcases hs with ⟨hcon, hbad, hgood⟩
      cases hcls : cert.cls <;> simp only [hcls]
      · -- good: indicator is 0, range ⟨0,0⟩
        have hge := hgood hcls
        have hn : ¬ dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (2 : ℝ)⁻¹ := by
          norm_num
          linarith
        simp [hn, IntegralBounds.Contains]
      · -- bad: indicator is 1, range ⟨1,1⟩
        have hlt : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (2 : ℝ)⁻¹ := by
          norm_num
          linarith [hbad hcls]
        simp [hlt, IntegralBounds.Contains]
      · -- unknown: range ⟨0,1⟩ contains 0 or 1
        by_cases hlt : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (2 : ℝ)⁻¹
        · simp [hlt, IntegralBounds.Contains]
        · simp [hlt, IntegralBounds.Contains]

end MtlxSpec.Certified
