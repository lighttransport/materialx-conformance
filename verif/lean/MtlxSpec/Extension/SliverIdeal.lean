import Mathlib
import MtlxSpec.Extension.SliverPowerMass

/-!
EXT-SUPPORT: EXT-001 — ideal-only sliver classifier for the α = 0.15, μ = 1/16 cell.

`certifySliverOhBox` goes through `certifyStretchedView`. That certifier also
requires the binary32 stretched-view schedule to be within `2^-20` of the real
value, a condition used only by the finite sampler error theorems. At the
EXT-001 cap-mass cell (`ax = ay = 0.15f`, `view = (0x3f7f7fe0, 0, 1/16)`) the
x-enclosure has width `1.125 · 2^-20`, so every sliver leaf returns `none`
(classified unknown). The sliver set itself is defined from the *real*
`anisotropicCapHalf` only, so this module drops the finite-schedule conditions:
`certifyStretchedViewReal` keeps just the finiteness/positivity guard and the
exact real enclosures, and the sliver leaf and mass bound are rebuilt on it.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

attribute [local instance] Classical.propDecidable
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

local instance sliverIdealFiniteDecidable (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

/-- Stretched-view enclosure from the real expression only (no binary32 schedule check). -/
def certifyStretchedViewReal (ax ay : Bits) (view : BitVec3) : Option StretchedViewCertificate := do
  if exponent ax<255 ∧ exponent ay<255 ∧ view.Finite ∧ 0<value ax ∧ 0<value ay ∧ 0<value view.z then do
    let env := stretchedViewInput ax ay view
    let length ← exactProgramBounds stretchedViewLengthExpr env
    let x ← exactProgramBounds stretchedViewExpr.x env
    let y ← exactProgramBounds stretchedViewExpr.y env
    let z ← exactProgramBounds stretchedViewExpr.z env
    some ⟨length,x,y,z⟩
  else none

theorem certifyStretchedViewReal_sources (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedViewReal ax ay view=some out) :
    (exponent ax<255 ∧ exponent ay<255 ∧ view.Finite ∧ 0<value ax ∧ 0<value ay ∧ 0<value view.z) ∧
    exactProgramBounds stretchedViewLengthExpr (stretchedViewInput ax ay view)=some out.length ∧
    exactProgramBounds stretchedViewExpr.x (stretchedViewInput ax ay view)=some out.x ∧
    exactProgramBounds stretchedViewExpr.y (stretchedViewInput ax ay view)=some out.y ∧
    exactProgramBounds stretchedViewExpr.z (stretchedViewInput ax ay view)=some out.z := by
  unfold certifyStretchedViewReal at h
  split_ifs at h with hi
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hi,hl,hx,hy,hz⟩

/-- `certifyIdealVndfHalfCell` on the ideal-only stretched view. -/
def certifyIdealVndfHalfCellReal (ax ay : Bits) (view : BitVec3) (a b c d : Rat) :
    Option IdealVndfHalfCellCertificate := do
  let s ← certifyStretchedViewReal ax ay view
  let cap ← certifyIdealCapCell s.z a b c d
  let half ← certifyIdealHalfCell (idealVndfHalfInputBox ax ay s cap)
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  some ⟨s,cap,refineCorrelatedHalf (idealVndfHalfInputBox ax ay s cap) m half⟩

theorem certifyIdealVndfHalfCellReal_sound (ax ay : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfHalfCellCertificate) (h : certifyIdealVndfHalfCellReal ax ay view a b c d=some out)
    (u v : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    ∀ k, (idealHalfCellBox out.half k).Contains
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v k) := by
  unfold certifyIdealVndfHalfCellReal at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cap,hcap,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := certifyStretchedViewReal_sources ax ay view s hs
  have hf := stretchedViewInput_finite ax ay view hp.1.1 hp.1.2.1 hp.1.2.2.1
  have hx := (exactProgramBounds_sound _ _ hf _ hp.2.2.1).2.1
  have hy := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.1).2.1
  have hz := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.2).2.1
  let sv := normalizedReal (anisoAxes (value ax) (value ay) view.realVector)
  change s.x.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 0) at hx
  change s.y.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 1) at hy
  change s.z.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 2) at hz
  rw [stretchedViewExpr_input_real] at hx hy hz
  have hc0 := certifyIdealCapCell_sound s.z a b c d cap hcap _ u v hz hu hv
  have hc : cap.x.Contains (capSample sv u v 0) ∧ cap.y.Contains (capSample sv u v 1) ∧
      cap.height.Contains (capSample sv u v 2) :=
    ⟨hc0.2.2.1,hc0.2.2.2,by simpa [sv,capSample,capPoint,BitVec3.realVector] using hc0.1⟩
  have hi : ∀ i, (idealVndfHalfInputBox ax ay s cap i).Contains
      ((![(value ax:ℝ),(value ay:ℝ),sv 0,sv 1,sv 2,capSample sv u v 0,capSample sv u v 1,
        capSample sv u v 2] : Fin 8 → ℝ) i) := by
    intro i
    fin_cases i
    · exact ⟨⟨hp.1.1,hp.1.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hp.1.2.1,hp.1.2.1⟩,le_rfl,le_rfl⟩
    · exact hx
    · exact hy
    · exact hz
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  have he := certifyIdealHalfCell_sound _ half hh (value ax) (value ay) sv (capSample sv u v) hi
  have hview : (0:ℝ)<(value view.z:ℝ) := by exact_mod_cast hp.1.2.2.2.2.2
  have hsunit : dot sv sv=1 := stretchedView_unit _ _ _ hview
  have hszpos : 0<sv 2 := stretchedView_z_pos _ _ _ hview
  have hszle := view_z_le_one sv hsunit
  have hdom : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 := by
    have hh := hcap
    unfold certifyIdealCapCell at hh
    split_ifs at hh with hd
    exact hd
  have hv0 : (0:ℝ) ≤ v := (by exact_mod_cast hdom.1 : (0:ℝ) ≤ c).trans hv.1
  have hv1 : v ≤ (1:ℝ) := hv.2.trans (by exact_mod_cast hdom.2.2 : (d:ℝ) ≤ 1)
  have hcapz : -1 ≤ capZ (sv 2) v ∧ capZ (sv 2) v ≤ 1 := by
    rw [capZ_eq]
    constructor <;> nlinarith
  have hcunit : dot (capSample sv u v) (capSample sv u v)=1 :=
    capPoint_unit _ _ hcapz.1 hcapz.2
  have hrawz : 0 ≤ sv 2+capSample sv u v 2 := by
    change 0 ≤ sv 2+capZ (sv 2) v
    rw [capZ_eq]
    nlinarith
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  have hrefined := refineCorrelatedHalf_sound _ m half (value ax) (value ay) sv (capSample sv u v)
    hi hsunit hcunit hrawz (certifyIdealHalfCell_length _ half hh _ _ _ _ hi) he
  have heq : idealRawVector (value ax) (value ay) sv (capSample sv u v)=
      anisotropicCapRaw (value ax) (value ay) view.realVector u v := by
    funext k
    fin_cases k <;> simp [idealRawVector,anisotropicCapRaw,capRaw,sv,add_comm]
  rw [heq] at hrefined
  exact hrefined

/-- Incidence enclosure `view · h` against cutoff `t`, ideal-only stretched view. -/
def certifySliverOhBoxReal (t : Rat) (ax ay : Bits) (view : BitVec3) (a b c d : Rat) :
    Option SliverOhBoxCertificate := do
  let h ← certifyIdealVndfHalfCellReal ax ay view a b c d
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

theorem certifySliverOhBoxReal_sound (t : Rat) (ax ay : Bits) (view : BitVec3)
    (a b c d : Rat) (out : SliverOhBoxCertificate)
    (h : certifySliverOhBoxReal t ax ay view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    let oh := dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v)
    (out.cls = .bad → oh < (t : ℝ)) ∧ (out.cls = .good → (t : ℝ) ≤ oh) := by
  unfold certifySliverOhBoxReal at h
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
  have hbx := certifyIdealVndfHalfCellReal_sound ax ay view a b c d half hhalf u v hu hv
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
  · intro hcls
    have hup := sliverOhClass_bad hcls
    have hupR : (value e2.upper : ℝ) < (t : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hup
    rw [hdot]
    exact lt_of_le_of_lt hsum.2.2 hupR
  · intro hcls
    have hlo := sliverOhClass_good hcls
    have hloR : (t : ℝ) ≤ (value e2.lower : ℝ) := (Rat.cast_le (K := ℝ)).mpr hlo
    rw [hdot]
    exact le_trans hloR hsum.2.1

/-- Sliver indicator leaf on the ideal-only classifier. -/
def sliverOhLeafReal (t : Rat) (ax ay : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds :=
  match certifySliverOhBoxReal t ax ay view a b c d with
  | none => some ⟨0, 1⟩
  | some cert => some (match cert.cls with
      | .bad => ⟨1, 1⟩
      | .good => ⟨0, 0⟩
      | .unknown => ⟨0, 1⟩)

theorem sliverOhLeafReal_sound (t : Rat) (ax ay : Bits) (view : BitVec3)
    (a b c d : Rat) (r : IntegralBounds)
    (h : sliverOhLeafReal t ax ay view a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet t ax ay view then (1 : ℝ) else 0) a b c d r := by
  unfold sliverOhLeafReal at h
  cases hco : certifySliverOhBoxReal t ax ay view a b c d with
  | none =>
      simp [hco] at h
      subst r
      intro u hu v hv
      by_cases hlt : (u, v) ∈ sliverUvSet t ax ay view
      · simp [hlt, IntegralBounds.Contains]
      · simp [hlt, IntegralBounds.Contains]
  | some cert =>
      simp [hco] at h
      subst r
      intro u hu v hv
      have hs := certifySliverOhBoxReal_sound t ax ay view a b c d cert hco u v hu hv
      dsimp only at hs
      rcases hs with ⟨hbad, hgood⟩
      cases hcls : cert.cls <;> simp only [hcls]
      · have hg := hgood hcls
        have : (u, v) ∉ sliverUvSet t ax ay view := by
          simp only [sliverUvSet, Set.mem_ofPred_eq, not_lt]; exact hg
        simp [this, IntegralBounds.Contains]
      · have hb := hbad hcls
        have : (u, v) ∈ sliverUvSet t ax ay view := by
          simp only [sliverUvSet, Set.mem_ofPred_eq]; exact hb
        simp [this, IntegralBounds.Contains]
      · by_cases hlt : (u, v) ∈ sliverUvSet t ax ay view
        · simp [hlt, IntegralBounds.Contains]
        · simp [hlt, IntegralBounds.Contains]

open MeasureTheory in
/-- Cap-input mass of the sliver from an ideal-only UV-partition certificate. -/
theorem sliverReal_mass_capInput_le (t : Rat) (ax ay : Bits) (view : BitVec3)
    (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition (sliverOhLeafReal t ax ay view) tree 0 1 0 1 = some out) :
    ∫ _ in sliverUvSet t ax ay view, (1 : ℝ) ∂capInputMeasure ≤ (out.integral.upper : ℝ) :=
  sliver_power_mass_capInput_le t ax ay view (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (sliverOhLeafReal t ax ay view)
    (fun a b c d r h => sliverOhLeafReal_sound t ax ay view a b c d r h) tree out hout

end MtlxSpec.Certified
