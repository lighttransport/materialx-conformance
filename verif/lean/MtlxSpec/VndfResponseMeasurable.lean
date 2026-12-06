import MtlxSpec.VndfRectangleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Measurability of the actual ideal VNDF response expression.
SPEC: MaterialX.PBRSpec.md L319-350
This is ideal real response; no finite PRNG distribution or numerical reserve
is inferred from measurability.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem Expr.measurableParametric {α : Type*} [MeasurableSpace α] (e : Expr) (env : α → Nat → ℝ)
    (he : ∀ i, Measurable (fun x => env x i)) : Measurable (fun x => e.real (env x)) := by
  induction e with
  | var i => exact he i
  | lit x => exact measurable_const
  | neg a ih => exact ih.neg
  | add a b ia ib => exact ia.add ib
  | sub a b ia ib => exact ia.sub ib
  | mul a b ia ib => exact ia.mul ib
  | inv a ih => exact measurable_const.div ih
  | divide a b ia ib => exact ia.div ib
  | sqrt a ih => exact ih.sqrt
  | ifLE0 c a b ic ia ib => exact Measurable.ite (measurableSet_le ic measurable_const) ia ib

theorem idealHalf_measurable (ax ay : ℝ) (view : Vec) (k : Fin 3) :
    Measurable (fun p : ℝ × ℝ => anisotropicCapHalf ax ay view p.1 p.2 k) := by
  unfold anisotropicCapHalf normalizedReal anisotropicCapRaw capRaw capSample capPoint capZ dot
  fin_cases k <;> dsimp <;> fun_prop

theorem dot_measurable {α : Type*} [MeasurableSpace α] (f g : α → Vec)
    (hf : ∀ k, Measurable (fun x => f x k)) (hg : ∀ k, Measurable (fun x => g x k)) :
    Measurable (fun x => dot (f x) (g x)) := by
  unfold dot
  exact ((hf 0).mul (hg 0) |>.add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))

theorem normalizedReal_measurable {α : Type*} [MeasurableSpace α] (f : α → Vec)
    (hf : ∀ k, Measurable (fun x => f x k)) (k : Fin 3) :
    Measurable (fun x => normalizedReal (f x) k) :=
  (hf k).div (dot_measurable f f hf hf).sqrt

theorem reflected_measurable {α : Type*} [MeasurableSpace α] (view : Vec) (f : α → Vec)
    (hf : ∀ k, Measurable (fun x => f x k)) (k : Fin 3) :
    Measurable (fun x => reflected view (f x) k) := by
  have hd := dot_measurable (fun _ => view) f (fun _ => measurable_const) hf
  unfold reflected
  exact ((measurable_const.mul hd).mul (hf k)).sub measurable_const

theorem transmitted_measurable {α : Type*} [MeasurableSpace α] (eta : ℝ) (view : Vec) (f : α → Vec)
    (hf : ∀ k, Measurable (fun x => f x k)) (k : Fin 3) :
    Measurable (fun x => transmitted eta view (f x) k) := by
  have hd := dot_measurable (fun _ => view) f (fun _ => measurable_const) hf
  unfold transmitted snellScale snellRoot
  fun_prop

theorem idealVndfCellPower_measurable (ax ay eta : Bits) (view : BitVec3) :
    Measurable (fun p : ℝ × ℝ => idealVndfCellPower ax ay eta view p.1 p.2) := by
  let half := fun p : ℝ × ℝ => anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2
  have hh : ∀ k, Measurable (fun p => half p k) := idealHalf_measurable _ _ _
  have hc := dot_measurable (fun _ => view.realVector) half (fun _ => measurable_const) hh
  have hr := reflected_measurable view.realVector half hh
  have ht := normalizedReal_measurable (fun p => transmitted (value eta) view.realVector (half p))
    (transmitted_measurable (value eta) view.realVector half hh)
  have hslots (i : Fin 13) : Measurable (fun p : ℝ × ℝ => halfCellIdealScalars ax ay eta view (half p) i) := by
    fin_cases i <;> dsimp only [halfCellIdealScalars,preparedIdealResponseScalars] <;>
      first | exact measurable_const | exact hc | exact hr _ | exact ht _ | exact (ht _).neg
  have he (i : Nat) : Measurable (fun p : ℝ × ℝ => preparedResponseRealEnv
      (halfCellIdealScalars ax ay eta view (half p)) i) := hslots _
  exact (Expr.measurableParametric anisotropicReflectionPowerExpr _ he).add
    (Expr.measurableParametric anisotropicTransmissionPowerExpr _ he)

theorem measurable_bounded_intervalIntegrable (f : ℝ → ℝ) (hf : Measurable f)
    (a b lower upper : ℝ) (hab : a≤b)
    (hb : ∀ x ∈ Icc a b, lower≤f x ∧ f x≤upper) : IntervalIntegrable f volume a b := by
  let bound := max |lower| |upper|
  apply (intervalIntegrable_const (c := bound)).mono_fun' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx' : x∈Icc a b := Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx)
  have hv := hb x hx'
  have hbound : |f x|≤bound := by
    apply abs_le.mpr
    constructor
    · have hl := neg_abs_le lower
      have hm : |lower|≤bound := le_max_left _ _
      linarith
    · exact hv.2.trans ((le_abs_self upper).trans (le_max_right _ _))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (le_trans (abs_nonneg lower) (le_max_left _ _))] using hbound

theorem parameter_intervalIntegral_measurable (f : ℝ × ℝ → ℝ) (hf : Measurable f) (c d : ℝ) :
    Measurable (fun u => ∫ v in c..d, f (u,v)) := by
  unfold intervalIntegral
  exact ((hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc c d))).sub
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc d c)))).measurable

theorem rectangle_integrable_of_measurable_bounded (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (a b c d lower upper : ℝ) (hab : a≤b) (hcd : c≤d)
    (hb : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, lower≤f (u,v) ∧ f (u,v)≤upper) :
    (∀ u ∈ Icc a b, IntervalIntegrable (fun v => f (u,v)) volume c d) ∧
    IntervalIntegrable (fun u => ∫ v in c..d, f (u,v)) volume a b := by
  have hi (u : ℝ) (hu : u∈Icc a b) := measurable_bounded_intervalIntegrable
    (fun v => f (u,v)) (hf.comp (measurable_const.prodMk measurable_id)) c d lower upper hcd (hb u hu)
  refine ⟨hi,measurable_bounded_intervalIntegrable _ (parameter_intervalIntegral_measurable f hf c d)
    a b ((d-c)*lower) ((d-c)*upper) hab ?_⟩
  intro u hu
  have hl := integral_mono_on hcd (intervalIntegrable_const (c := lower)) (hi u hu)
    (fun v hv => (hb u hu v hv).1)
  have hh := integral_mono_on hcd (hi u hu) (intervalIntegrable_const (c := upper))
    (fun v hv => (hb u hu v hv).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using And.intro hl hh

theorem idealResponseRectangle_integrable (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (hab : a≤b) (hcd : c≤d) :
    (∀ u ∈ Icc (a:ℝ) b, IntervalIntegrable (idealVndfCellPower ax ay eta view u) volume (c:ℝ) d) ∧
    IntervalIntegrable (fun u => ∫ v in (c:ℝ)..d, idealVndfCellPower ax ay eta view u v) volume (a:ℝ) b := by
  apply rectangle_integrable_of_measurable_bounded (fun p => idealVndfCellPower ax ay eta view p.1 p.2)
    (idealVndfCellPower_measurable ax ay eta view) a b c d
    (value out.response.response.joint.lower) (value out.response.response.joint.upper)
    (by exact_mod_cast hab) (by exact_mod_cast hcd)
  intro u hu v hv
  exact (certifyIdealVndfResponseCell_sound ax ay eta view a b c d out h u v hu hv).2

theorem idealResponseRectangleBounds_complete (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (hab : a≤b) (hcd : c≤d) :
    (idealResponseRectangleBounds out a b c d).Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  have hi := idealResponseRectangle_integrable ax ay eta view a b c d out h hab hcd
  exact idealResponseRectangleBounds_sound ax ay eta view a b c d out h hab hcd hi.1 hi.2

theorem idealResponseRectangleFixed_complete (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (hab : a≤b) (hcd : c≤d) :
    (FixedIntegralBounds.ofRational (idealResponseRectangleBounds out a b c d)).toRational.Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  FixedIntegralBounds.ofRational_contains _ _
    (idealResponseRectangleBounds_complete ax ay eta view a b c d out h hab hcd)

end MtlxSpec.Certified
