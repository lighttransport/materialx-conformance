import MtlxSpec.IdealHalfCell
import MtlxSpec.FixedIntegralBounds

/-! Real UV rectangle integration for ideal VNDF response cells.
SPEC: MaterialX.PBRSpec.md L319-350
Integrability is explicit. Local enclosure and split theorems do not assert that
an arbitrary collection covers the unit square or that a rejected cell is passive.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def uvRectangleIntegral (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  ∫ u in a..b, ∫ v in c..d, f u v

theorem uvRectangleIntegral_bounds (f : ℝ → ℝ → ℝ) (a b c d lower upper : ℝ)
    (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u ∈ Icc a b, IntervalIntegrable (f u) volume c d)
    (ho : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (hb : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, lower≤f u v ∧ f u v≤upper) :
    (b-a)*(d-c)*lower ≤ uvRectangleIntegral f a b c d ∧
    uvRectangleIntegral f a b c d ≤ (b-a)*(d-c)*upper := by
  have hinner (u : ℝ) (hu : u∈Icc a b) :
      (d-c)*lower ≤ (∫ v in c..d, f u v) ∧ (∫ v in c..d, f u v) ≤ (d-c)*upper := by
    have hl := integral_mono_on hcd (intervalIntegrable_const (c := lower)) (hi u hu)
      (fun v hv => (hb u hu v hv).1)
    have hh := integral_mono_on hcd (hi u hu) (intervalIntegrable_const (c := upper))
      (fun v hv => (hb u hu v hv).2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro hl hh
  have hl := integral_mono_on hab (intervalIntegrable_const (c := (d-c)*lower)) ho
    (fun u hu => (hinner u hu).1)
  have hh := integral_mono_on hab ho (intervalIntegrable_const (c := (d-c)*upper))
    (fun u hu => (hinner u hu).2)
  simpa only [uvRectangleIntegral,intervalIntegral.integral_const,smul_eq_mul,mul_assoc] using And.intro hl hh

theorem uvRectangleIntegral_fallback (f : ℝ → ℝ → ℝ) (a b c d : ℝ)
    (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u ∈ Icc a b, IntervalIntegrable (f u) volume c d)
    (ho : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (hb : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, 0≤f u v ∧ f u v≤1) :
    0≤uvRectangleIntegral f a b c d ∧ uvRectangleIntegral f a b c d≤(b-a)*(d-c) := by
  simpa using uvRectangleIntegral_bounds f a b c d 0 1 hab hcd hi ho hb

theorem uvRectangleIntegral_split_u (f : ℝ → ℝ → ℝ) (a b e c d : ℝ)
    (hab : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (hbe : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume b e) :
    uvRectangleIntegral f a b c d+uvRectangleIntegral f b e c d=uvRectangleIntegral f a e c d :=
  integral_add_adjacent_intervals hab hbe

theorem uvRectangleIntegral_split_v (f : ℝ → ℝ → ℝ) (a b c d e : ℝ)
    (hcd : ∀ u, IntervalIntegrable (f u) volume c d)
    (hde : ∀ u, IntervalIntegrable (f u) volume d e)
    (ho1 : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (ho2 : IntervalIntegrable (fun u => ∫ v in d..e, f u v) volume a b) :
    uvRectangleIntegral f a b c d+uvRectangleIntegral f a b d e=uvRectangleIntegral f a b c e := by
  unfold uvRectangleIntegral
  rw [← intervalIntegral.integral_add ho1 ho2]
  apply intervalIntegral.integral_congr
  intro u hu
  exact integral_add_adjacent_intervals (hcd u) (hde u)

noncomputable def idealVndfCellPower (ax ay eta : Bits) (view : BitVec3) (u v : ℝ) : ℝ :=
  let env := preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
    (anisotropicCapHalf (value ax) (value ay) view.realVector u v))
  anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env

def idealResponseRectangleBounds (out : IdealVndfResponseCellCertificate) (a b c d : Rat) : IntegralBounds :=
  ⟨(b-a)*(d-c)*value out.response.response.joint.lower,
   (b-a)*(d-c)*value out.response.response.joint.upper⟩

theorem idealResponseRectangleBounds_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u ∈ Icc (a:ℝ) b, IntervalIntegrable (idealVndfCellPower ax ay eta view u) volume (c:ℝ) d)
    (ho : IntervalIntegrable (fun u => ∫ v in (c:ℝ)..d, idealVndfCellPower ax ay eta view u v) volume (a:ℝ) b) :
    (idealResponseRectangleBounds out a b c d).Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  have hb (u : ℝ) (hu : u∈Icc (a:ℝ) b) (v : ℝ) (hv : v∈Icc (c:ℝ) d) :=
    (certifyIdealVndfResponseCell_sound ax ay eta view a b c d out h u v hu hv).2
  have he := uvRectangleIntegral_bounds (idealVndfCellPower ax ay eta view) a b c d
    (value out.response.response.joint.lower) (value out.response.response.joint.upper)
    (by exact_mod_cast hab) (by exact_mod_cast hcd) hi ho hb
  simpa only [idealResponseRectangleBounds,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using he

theorem idealResponseRectangleFixed_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u ∈ Icc (a:ℝ) b, IntervalIntegrable (idealVndfCellPower ax ay eta view u) volume (c:ℝ) d)
    (ho : IntervalIntegrable (fun u => ∫ v in (c:ℝ)..d, idealVndfCellPower ax ay eta view u v) volume (a:ℝ) b) :
    (FixedIntegralBounds.ofRational (idealResponseRectangleBounds out a b c d)).toRational.Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  FixedIntegralBounds.ofRational_contains _ _
    (idealResponseRectangleBounds_sound ax ay eta view a b c d out h hab hcd hi ho)

theorem rectangleFixedSum_contains (cells : List (IntegralBounds × ℝ))
    (hc : ∀ cell ∈ cells, cell.1.Contains cell.2) :
    (fixedSum (cells.map Prod.fst)).toRational.Contains (cells.map Prod.snd).sum := by
  have hr : (rationalSum (cells.map Prod.fst)).Contains (cells.map Prod.snd).sum := by
    induction cells with
    | nil => norm_num [rationalSum,IntegralBounds.Contains]
    | cons cell rest ih =>
      have hcell := hc cell (by simp)
      have hrest := ih (fun x hx => hc x (by simp [hx]))
      simpa only [List.map_cons,List.sum_cons,rationalSum] using
        IntegralBounds.add_sound _ _ _ _ hcell hrest
  have ho := fixedSum_outward (cells.map Prod.fst)
  have hl : ((fixedSum (cells.map Prod.fst)).toRational.lower:ℝ) ≤ ((rationalSum (cells.map Prod.fst)).lower:ℝ) := by exact_mod_cast ho.1
  have hu : ((rationalSum (cells.map Prod.fst)).upper:ℝ) ≤ ((fixedSum (cells.map Prod.fst)).toRational.upper:ℝ) := by exact_mod_cast ho.2
  exact ⟨hl.trans hr.1,hr.2.trans hu⟩

end MtlxSpec.Certified
