import Mathlib
import MtlxSpec.Extension.SliverIdeal
import MtlxSpec.Extension.CertifiedAbsSplit
import MtlxSpec.AlbedoCachedWitness

/-!
EXT-SUPPORT: EXT-001 — kernel-checked cap-sliver mass at the α = 0.15, μ = 1/16 cell.

The leaf `capSliverLeaf` reserves the rectangle `[1/2 - 2^-9, 1/2 + 2^-9] × [1 - 2^-5, 1]`
(enclosure `[0, 1]`, always sound for an indicator). Everywhere else it uses the
ideal-only classifier `sliverOhLeafReal` at cutoff `ρ = 1/1000`. A partition whose
`checkUvPartition` upper integral is at most `capMassUnweighted = 1/5000` bounds
the cap-input mass of the sliver `{view · h < ρ}`. The generated module
`CapSliverCertData` supplies that partition check, kernel-checked chunk by chunk.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

attribute [local instance] Classical.propDecidable
open Binary32 Real MtlxSpec.Transport

/-- `ax = ay = 0.15f`. -/
def capSliverAlpha : Bits := 0x3e19999a
/-- `view = (sqrt(1 - 1/256), 0, 1/16)` in binary32. -/
def capSliverView : BitVec3 := ⟨0x3f7f7fe0, 0, 0x3d800000⟩
def capSliverRho : Rat := 1 / 1000
def capReserveLo : Rat := 1/2 - 1/512
def capReserveHi : Rat := 1/2 + 1/512
def capReserveV : Rat := 1 - 1/32

deriving instance DecidableEq for StretchedViewCertificate

/-- The stretched-view enclosure of this cell, computed once (leaf-independent). -/
def capStretched : StretchedViewCertificate :=
  ⟨⟨1042685808, 1042685814⟩, ⟨1064058162, 1064058180⟩, ⟨2147483649, 1⟩, ⟨1053114467, 1053114480⟩⟩

set_option maxRecDepth 100000 in
theorem capStretched_eq :
    certifyStretchedViewReal capSliverAlpha capSliverAlpha capSliverView = some capStretched := by
  decide +kernel

/-- `certifySliverOhBoxReal` with the stretched view supplied (same computation). -/
def capSliverBox (a b c d : Rat) : Option SliverOhBoxCertificate := do
  let h ← (do
    let cap ← certifyIdealCapCell capStretched.z a b c d
    let half ← certifyIdealHalfCell (idealVndfHalfInputBox capSliverAlpha capSliverAlpha capStretched cap)
    let m := (roundRat (min 1 (min ((value capSliverAlpha)^2) ((value capSliverAlpha)^2))) false).bits
    some (⟨capStretched,cap,refineCorrelatedHalf
      (idealVndfHalfInputBox capSliverAlpha capSliverAlpha capStretched cap) m half⟩ :
        IdealVndfHalfCellCertificate))
  let hb := idealHalfCellBox h.half
  let vx ← rangePoint capSliverView.x
  let vy ← rangePoint capSliverView.y
  let vz ← rangePoint capSliverView.z
  let ex ← rangeMul vx (hb 0)
  let ey ← rangeMul vy (hb 1)
  let ez ← rangeMul vz (hb 2)
  let e1 ← rangeAdd ex ey
  let e2 ← rangeAdd e1 ez
  some ⟨h, e2, sliverOhClass capSliverRho e2⟩

theorem capSliverBox_eq (a b c d : Rat) :
    capSliverBox a b c d =
      certifySliverOhBoxReal capSliverRho capSliverAlpha capSliverAlpha capSliverView a b c d := by
  unfold certifySliverOhBoxReal certifyIdealVndfHalfCellReal
  rw [capStretched_eq]
  rfl

def capSliverLeaf (a b c d : Rat) : Option IntegralBounds :=
  if capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c then some ⟨0, 1⟩
  else match capSliverBox a b c d with
    | none => some ⟨0, 1⟩
    | some cert => some (match cert.cls with
        | .bad => ⟨1, 1⟩
        | .good => ⟨0, 0⟩
        | .unknown => ⟨0, 1⟩)

theorem capSliverLeaf_eq (a b c d : Rat) :
    capSliverLeaf a b c d =
      if capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c then some ⟨0, 1⟩
      else sliverOhLeafReal capSliverRho capSliverAlpha capSliverAlpha capSliverView a b c d := by
  unfold capSliverLeaf sliverOhLeafReal
  rw [capSliverBox_eq]
  split_ifs <;> rfl

theorem capSliverLeaf_sound (a b c d : Rat) (r : IntegralBounds)
    (h : capSliverLeaf a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        then (1 : ℝ) else 0) a b c d r := by
  rw [capSliverLeaf_eq] at h
  split_ifs at h with hR
  · cases Option.some.inj h
    intro u _ v _
    by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
    · simp [hp, IntegralBounds.Contains]
    · simp [hp, IntegralBounds.Contains]
  · exact sliverOhLeafReal_sound _ _ _ _ a b c d r h

open MeasureTheory in
/-- Sliver mass from any partition certificate for `capSliverLeaf`. -/
theorem capSliver_mass_of_partition (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition capSliverLeaf tree 0 1 0 1 = some out) :
    ∫ _ in sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, (1 : ℝ)
      ∂capInputMeasure ≤ (out.integral.upper : ℝ) :=
  sliver_power_mass_capInput_le capSliverRho capSliverAlpha capSliverAlpha capSliverView
    (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) capSliverLeaf
    (fun a b c d r h => capSliverLeaf_sound a b c d r h) tree out hout

/-- Composition step used by the generated certificate: a `splitU` node checks to
the join of its children. -/
theorem checkUvPartition_splitU_of (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds)
    (q a b c d : Rat) (l r : UvPartition) (ol or : UvPartitionBounds)
    (hq : a ≤ q ∧ q ≤ b)
    (hl : checkUvPartition leaf l a q c d = some ol)
    (hr : checkUvPartition leaf r q b c d = some or) :
    checkUvPartition leaf (.splitU q l r) a b c d = some (ol.join or) := by
  simp [checkUvPartition, hq, hl, hr]

theorem checkUvPartition_splitV_of (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds)
    (q a b c d : Rat) (l r : UvPartition) (ol or : UvPartitionBounds)
    (hq : c ≤ q ∧ q ≤ d)
    (hl : checkUvPartition leaf l a b c q = some ol)
    (hr : checkUvPartition leaf r a b q d = some or) :
    checkUvPartition leaf (.splitV q l r) a b c d = some (ol.join or) := by
  simp [checkUvPartition, hq, hl, hr]

/-- Sliver-mass bound targeted by the generated certificate (fits the α = 0.15 budget). -/
def capSliverBound : Rat := 1 / 4000

theorem sampling_budget_alpha015_capSliver :
    ((2 : ℝ)⁻¹ ^ 24) * (1 - 3 / 2000) +
        (1 + (2 : ℝ)⁻¹ ^ 24) *
          (1101 / 1000000 + (1 + (2 : ℝ)⁻¹ ^ 24) * (capSliverBound : ℝ)) ≤ 3 / 2000 := by
  norm_num [capSliverBound]

open MeasureTheory MtlxSpec.Transport in
/-- α = 0.15 sampling-path energy over the actual UV sampling measure, with the bad set
the certified grazing sliver. `hm` is supplied by the generated partition certificate;
`hgood` (good-set weight error at `view · h ≥ 1/1000`) remains a premise. -/
theorem sampling_energy_alpha015_capSliver {f fh : ℝ × ℝ → ℝ} {v : ℝ}
    (hm : (capInputMeasure (sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView)).toReal ≤
      (capSliverBound : ℝ))
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f capInputMeasure) (hfh : Integrable fh capInputMeasure)
    (hgood : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView,
      |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hE : ∫ x, f x ∂capInputMeasure ≤ 1 - 3 / 2000)
    (hv : MtlxSpec.LobeError.Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂capInputMeasure) v) :
    v ≤ 1 := by
  have := capInputMeasure_probability
  set S := sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
  have hS : MeasurableSet S := sliverUvSet_measurable _ _ _ _
  have hbad : ∀ x ∉ Sᶜ, |fh x - f x| ≤ (1 + (2 : ℝ)⁻¹ ^ 24) := by
    intro x _
    exact MtlxSpec.LobeError.abs_err_of_weight_range (hf0 x) (hf1 x) (hfh0 x) (hfh1 x) (by norm_num)
  have hm' : (capInputMeasure Sᶜᶜ).toReal ≤ (capSliverBound : ℝ) := by rwa [compl_compl]
  have hmass : ∫ x in Sᶜᶜ, (1 + (2 : ℝ)⁻¹ ^ 24) ∂capInputMeasure ≤
      (1 + (2 : ℝ)⁻¹ ^ 24) * (capSliverBound : ℝ) :=
    MtlxSpec.LobeError.bad_set_mass capInputMeasure hS.compl (by norm_num) hm'
  have hb0 : (0 : ℝ) ≤ (1 + (2 : ℝ)⁻¹ ^ 24) * (capSliverBound : ℝ) := by
    norm_num [capSliverBound]
  exact MtlxSpec.LobeError.sampling_energy_of_split_abs capInputMeasure hS.compl (by norm_num)
    (by norm_num) hb0 hf0 hf hfh (integrable_const _) (fun x hx => hgood x hx) hbad hmass hE
    (by norm_num) (by norm_num) hv sampling_budget_alpha015_capSliver

end MtlxSpec.Certified
