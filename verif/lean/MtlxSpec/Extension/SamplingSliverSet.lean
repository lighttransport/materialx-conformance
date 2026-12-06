import Mathlib
import MtlxSpec.SamplingMassBound

/-!
EXT-SUPPORT: EXT-001 — parameterised sublevel sliver mass certificate.

`MtlxSpec.Certified.samplingBadUvSet` fixes the incidence cutoff at 1/2.  For the
EXT-001 cap-mass argument we need the same certified UV partition machinery at a
small cutoff `t = rho`, i.e. the set `{p | view·h(p) < t}`.  This module parameterises
the classifier and repeats the soundness/mass theorems with `t` as data.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

inductive SliverOhClass where
  | good | bad | unknown
  deriving Repr, DecidableEq

structure SliverOhBoxCertificate where
  half : IdealVndfHalfCellCertificate
  oh : Enclosure
  cls : SliverOhClass

/-- Classify an incidence enclosure against the parameterised cutoff. -/
def sliverOhClass (t : Rat) (e : Enclosure) : SliverOhClass :=
  if value e.upper < t then .bad
  else if t ≤ value e.lower then .good
  else .unknown

theorem sliverOhClass_bad {t : Rat} {e : Enclosure} (h : sliverOhClass t e = .bad) :
    value e.upper < t := by
  by_contra hn
  unfold sliverOhClass at h
  split_ifs at h <;> simp_all

theorem sliverOhClass_good {t : Rat} {e : Enclosure} (h : sliverOhClass t e = .good) :
    t ≤ value e.lower := by
  by_contra hn
  unfold sliverOhClass at h
  split_ifs at h <;> simp_all

/-- Certify the incidence class of a UV rectangle against cutoff `t`. -/
def certifySliverOhBox (t : Rat) (ax ay : Bits) (view : BitVec3) (a b c d : Rat) :
    Option SliverOhBoxCertificate := do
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
  some ⟨h, e2, sliverOhClass t e2⟩

/-- Soundness of the parameterised incidence enclosure and class. -/
theorem certifySliverOhBox_sound (t : Rat) (ax ay : Bits) (view : BitVec3)
    (a b c d : Rat) (out : SliverOhBoxCertificate)
    (h : certifySliverOhBox t ax ay view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    let oh := dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v)
    out.oh.Contains oh ∧
    (out.cls = .bad → oh < (t : ℝ)) ∧
    (out.cls = .good → (t : ℝ) ≤ oh) := by
  unfold certifySliverOhBox at h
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
  dsimp only [sliverOhClass] at hhalf hvx hvy hvz hex hey hez he1 he2 ⊢
  have hbx := certifyIdealVndfHalfCell_sound ax ay view a b c d half hhalf u v hu hv
  have hvxs := rangePoint_sound view.x vx hvx
  have hvys := rangePoint_sound view.y vy hvy
  have hvzs := rangePoint_sound view.z vz hvz
  let hw := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  have hexs := rangeMul_sound vx (idealHalfCellBox half.half 0) ex
    (value view.x : ℝ) (hw 0) hvxs.2 (hbx 0) hex
  have heys := rangeMul_sound vy (idealHalfCellBox half.half 1) ey
    (value view.y : ℝ) (hw 1) hvys.2 (hbx 1) hey
  have hezs := rangeMul_sound vz (idealHalfCellBox half.half 2) ez
    (value view.z : ℝ) (hw 2) hvzs.2 (hbx 2) hez
  have he1s := rangeAdd_sound ex ey e1 _ _ hexs heys he1
  have he2s := rangeAdd_sound e1 ez e2 _ _ he1s hezs he2
  have hsum : e2.Contains ((value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 +
      (value view.z : ℝ) * hw 2) := he2s
  have hdot : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) =
      (value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 + (value view.z : ℝ) * hw 2 := by
    dsimp [hw]
    simp [dot, BitVec3.realVector, add_assoc]
  constructor
  · change e2.Contains (dot view.realVector hw)
    rwa [hdot]
  constructor
  · intro hcls
    change sliverOhClass t e2 = .bad at hcls
    have hup := sliverOhClass_bad hcls
    have hupR : (value e2.upper : ℝ) < (t : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hup
    rw [hdot]
    exact lt_of_le_of_lt hsum.2.2 hupR
  · intro hcls
    change sliverOhClass t e2 = .good at hcls
    have hlo := sliverOhClass_good hcls
    have hloR : (t : ℝ) ≤ (value e2.lower : ℝ) := (Rat.cast_le (K := ℝ)).mpr hlo
    rw [hdot]
    exact le_trans hloR hsum.2.1

/-- The sliver indicator leaf. -/
def sliverOhLeaf (t : Rat) (ax ay : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds :=
  match certifySliverOhBox t ax ay view a b c d with
  | none => some ⟨0, 1⟩
  | some cert => some (match cert.cls with
      | .bad => ⟨1, 1⟩
      | .good => ⟨0, 0⟩
      | .unknown => ⟨0, 1⟩)

theorem sliverOhLeaf_sound (t : Rat) (ax ay : Bits) (view : BitVec3)
    (a b c d : Rat) (r : IntegralBounds)
    (h : sliverOhLeaf t ax ay view a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ =>
        if dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) < (t : ℝ)
        then (1 : ℝ) else 0) a b c d r := by
  unfold sliverOhLeaf at h
  cases hco : certifySliverOhBox t ax ay view a b c d with
  | none =>
      simp [hco] at h
      subst r
      intro u hu v hv
      by_cases hlt : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (t : ℝ)
      · simp [hlt, IntegralBounds.Contains]
      · simp [hlt, IntegralBounds.Contains]
  | some cert =>
      simp [hco] at h
      subst r
      intro u hu v hv
      have hs := certifySliverOhBox_sound t ax ay view a b c d cert hco u v hu hv
      dsimp only at hs
      rcases hs with ⟨hcon, hbad, hgood⟩
      cases hcls : cert.cls <;> simp only [hcls]
      · have hg := hgood hcls
        simp [IntegralBounds.Contains, not_lt.mpr hg]
      · have hb := hbad hcls
        simp [IntegralBounds.Contains, hb]
      · by_cases hlt : dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (t : ℝ)
        · simp [hlt, IntegralBounds.Contains]
        · simp [hlt, IntegralBounds.Contains]

/-- The parameterised sublevel set in UV coordinates. -/
def sliverUvSet (t : Rat) (ax ay : Bits) (view : BitVec3) : Set (ℝ × ℝ) :=
  {p | dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) < (t : ℝ)}

theorem sliverUvSet_measurable (t : Rat) (ax ay : Bits) (view : BitVec3) :
    MeasurableSet (sliverUvSet t ax ay view) := by
  unfold sliverUvSet dot
  have hh : Measurable (fun p : ℝ × ℝ =>
      anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) :=
    anisotropicCapHalf_measurable (value ax) (value ay) view.realVector
  exact measurableSet_lt
    ((((hh.eval (a := (0 : Fin 3))).const_mul (view.realVector 0)).add
      ((hh.eval (a := (1 : Fin 3))).const_mul (view.realVector 1))).add
      ((hh.eval (a := (2 : Fin 3))).const_mul (view.realVector 2)))
    measurable_const

/-- Cap-input mass of the sliver is bounded by the UV-partition certificate. -/
theorem sliver_mass_capInput_le (t : Rat) (ax ay : Bits) (view : BitVec3)
    (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition (sliverOhLeaf t ax ay view) tree 0 1 0 1 = some out) :
    capInputMeasure (sliverUvSet t ax ay view) ≤ ENNReal.ofReal (out.integral.upper : ℝ) := by
  classical
  let B := sliverUvSet t ax ay view
  let f : ℝ × ℝ → ℝ := fun p => if p ∈ B then (1 : ℝ) else 0
  have hB : MeasurableSet B := sliverUvSet_measurable t ax ay view
  have hf : Measurable f := by
    have heq : f = B.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [f, hp]
    rw [heq]
    exact measurable_const.indicator hB
  have hs := checkUvPartition_sound (sliverOhLeaf t ax ay view) f hf
    (fun a b c d r h => sliverOhLeaf_sound t ax ay view a b c d r h)
    tree 0 1 0 1 out hout
  have hint : uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1 ≤ out.integral.upper := by
    simpa using hs.2.2.2.2
  have hfin : (volume : Measure (ℝ × ℝ)) vndfUvDomain < ∞ := by
    rw [vndfUvDomain, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_prod]
    norm_num
  haveI : IsFiniteMeasure capInputMeasure := ⟨by
    rw [capInputMeasure_eq_interior, Measure.restrict_apply_univ]
    exact hfin⟩
  have hfi : Integrable f capInputMeasure :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by by_cases hp : p ∈ B <;> simp [f, hp]))
  haveI : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by infer_instance
  have hfi' : Integrable (fun p : ℝ × ℝ => f p)
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by by_cases hp : p ∈ B <;> simp [f, hp]))
  have hbridge := uvRectangleIntegral_eq_capInput (fun u v => f (u, v)) hfi'
  have hof : ENNReal.ofReal (uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1) =
      ∫⁻ p, ENNReal.ofReal (f p) ∂capInputMeasure := by
    rw [hbridge]
    exact ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [f, hp]))
  have hlin : (∫⁻ p, ENNReal.ofReal (f p) ∂capInputMeasure) = capInputMeasure B := by
    have heq : (fun p : ℝ × ℝ => ENNReal.ofReal (f p)) =
        B.indicator (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [f, hp]
    rw [heq]
    exact lintegral_indicator_one hB
  calc
    capInputMeasure B = ENNReal.ofReal (uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1) := by
      rw [hof, hlin]
    _ ≤ ENNReal.ofReal (out.integral.upper : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast hint)

end MtlxSpec.Certified
