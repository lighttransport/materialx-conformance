import MtlxSpec.VndfResponseMeasurable
import MtlxSpec.VndfUnitFallback
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Certified tensor midpoint accumulation from explicit Taylor remainder bounds.
SPEC: MaterialX.PBRSpec.md L319-350
Actual material Taylor bounds remain a separate obligation; a quadrature
estimate alone is never substituted for an integral certificate.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem midpoint_square_integral (a b : ℝ) :
    (∫ x in a..b, (x-(a+b)/2)^2)=(b-a)^3/12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2),integral_pow]
  norm_num
  ring

theorem midpoint_affine_integral (a b value slope : ℝ) :
    (∫ x in a..b, value+slope*(x-(a+b)/2))=(b-a)*value := by
  have h1 : IntervalIntegrable (fun _ : ℝ => value) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => slope*(x-(a+b)/2)) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x),integral_id]
  simp only [smul_eq_mul]
  ring

theorem midpoint_taylor_integral_error (f : ℝ → ℝ) (a b slope M : ℝ) (hab : a≤b)
    (hi : IntervalIntegrable f volume a b)
    (ht : ∀ x ∈ Icc a b, |f x-(f ((a+b)/2)+slope*(x-(a+b)/2))|≤M/2*(x-(a+b)/2)^2) :
    |(∫ x in a..b, f x)-(b-a)*f ((a+b)/2)|≤M*(b-a)^3/24 := by
  have hlin : IntervalIntegrable (fun x => f ((a+b)/2)+slope*(x-(a+b)/2)) volume a b :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hpoly : IntervalIntegrable (fun x => M/2*(x-(a+b)/2)^2) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hb := norm_integral_le_of_norm_le (μ := volume) (f := fun x => f x-(f ((a+b)/2)+slope*(x-(a+b)/2))) hab
    (Filter.Eventually.of_forall (fun x hx => by simpa only [Real.norm_eq_abs] using ht x (Ioc_subset_Icc_self hx))) hpoly
  rw [intervalIntegral.integral_sub hi hlin,midpoint_affine_integral] at hb
  rw [intervalIntegral.integral_const_mul,midpoint_square_integral] at hb
  simpa only [Real.norm_eq_abs] using (hb.trans_eq (by ring))

theorem tensor_midpoint_integral_error (f : ℝ → ℝ → ℝ) (a b c d su Mu Mv : ℝ)
    (sv : ℝ → ℝ) (hab : a≤b) (hcd : c≤d)
    (hi : ∀ u ∈ Icc a b, IntervalIntegrable (f u) volume c d)
    (ho : IntervalIntegrable (fun u => ∫ v in c..d, f u v) volume a b)
    (hm : IntervalIntegrable (fun u => f u ((c+d)/2)) volume a b)
    (htu : ∀ u ∈ Icc a b, |f u ((c+d)/2)-(f ((a+b)/2) ((c+d)/2)+su*(u-(a+b)/2))|≤Mu/2*(u-(a+b)/2)^2)
    (htv : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d,
      |f u v-(f u ((c+d)/2)+sv u*(v-(c+d)/2))|≤Mv/2*(v-(c+d)/2)^2) :
    |uvRectangleIntegral f a b c d-(b-a)*(d-c)*f ((a+b)/2) ((c+d)/2)|≤
      (b-a)*(d-c)*(Mu*(b-a)^2+Mv*(d-c)^2)/24 := by
  have hv (u : ℝ) (hu : u∈Icc a b) := midpoint_taylor_integral_error (f u) c d (sv u) Mv hcd (hi u hu) (htv u hu)
  have hu := midpoint_taylor_integral_error (fun u => f u ((c+d)/2)) a b su Mu hab hm htu
  have houter := norm_integral_le_of_norm_le (μ := volume)
    (f := fun u => (∫ v in c..d, f u v)-(d-c)*f u ((c+d)/2)) hab
    (Filter.Eventually.of_forall (fun u hu => by simpa only [Real.norm_eq_abs] using hv u (Ioc_subset_Icc_self hu)))
    (intervalIntegrable_const (c := Mv*(d-c)^3/24))
  rw [intervalIntegral.integral_sub ho (hm.const_mul (d-c)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at houter
  simp only [Real.norm_eq_abs,smul_eq_mul] at houter
  have hscaled := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hcd)
  have heq : uvRectangleIntegral f a b c d-(b-a)*(d-c)*f ((a+b)/2) ((c+d)/2)=
      ((∫ u in a..b, ∫ v in c..d, f u v)-(d-c)*(∫ u in a..b, f u ((c+d)/2)))+
      (d-c)*((∫ u in a..b, f u ((c+d)/2))-(b-a)*f ((a+b)/2) ((c+d)/2)) := by
    unfold uvRectangleIntegral
    ring
  rw [heq]
  have hs : |(d-c)*((∫ u in a..b, f u ((c+d)/2))-(b-a)*f ((a+b)/2) ((c+d)/2))|≤
      (d-c)*(Mu*(b-a)^3/24) := by
    simpa only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hcd)] using hscaled
  have he := (abs_add_le _ _).trans (add_le_add houter hs)
  exact he.trans_eq (by ring)

def midpointErrorQ (a b c d Mu Mv : Rat) : Rat := (Mu*(b-a)^2+Mv*(d-c)^2)/24

def midpointRectangleBounds (center : Enclosure) (a b c d Mu Mv : Rat) : IntegralBounds :=
  let area := (b-a)*(d-c)
  let error := midpointErrorQ a b c d Mu Mv
  ⟨area*(value center.lower-error),area*(value center.upper+error)⟩

theorem midpointRectangleBounds_sound (center : Enclosure) (a b c d Mu Mv : Rat)
    (value integral : ℝ) (hab : a≤b) (hcd : c≤d) (hc : center.Contains value)
    (he : |integral-((b-a)*(d-c):Rat)*value|≤
      (((b-a)*(d-c):Rat):ℝ)*(midpointErrorQ a b c d Mu Mv:ℝ)) :
    (midpointRectangleBounds center a b c d Mu Mv).Contains integral := by
  have ha : (0:ℝ)≤(((b-a)*(d-c):Rat):ℝ) := by exact_mod_cast mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
  have hl := mul_le_mul_of_nonneg_left hc.2.1 ha
  have hu := mul_le_mul_of_nonneg_left hc.2.2 ha
  have herr := abs_le.mp he
  unfold midpointRectangleBounds IntegralBounds.Contains
  push_cast at hl hu herr ⊢
  constructor <;> nlinarith

theorem idealVndf_midpoint_error (ax ay eta : Bits) (view : BitVec3)
    (heta : 0≤value eta) (hview : 0<value view.z)
    (a b c d : ℝ) (hab : a≤b) (hc0 : 0≤c) (hcd : c≤d) (hd1 : d≤1)
    (su Mu Mv : ℝ) (sv : ℝ → ℝ)
    (htu : ∀ u ∈ Icc a b,
      |idealVndfCellPower ax ay eta view u ((c+d)/2)-
       (idealVndfCellPower ax ay eta view ((a+b)/2) ((c+d)/2)+su*(u-(a+b)/2))|≤Mu/2*(u-(a+b)/2)^2)
    (htv : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d,
      |idealVndfCellPower ax ay eta view u v-
       (idealVndfCellPower ax ay eta view u ((c+d)/2)+sv u*(v-(c+d)/2))|≤Mv/2*(v-(c+d)/2)^2) :
    |uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d-
      (b-a)*(d-c)*idealVndfCellPower ax ay eta view ((a+b)/2) ((c+d)/2)|≤
      (b-a)*(d-c)*(Mu*(b-a)^2+Mv*(d-c)^2)/24 := by
  have hf := idealVndfCellPower_measurable ax ay eta view
  have hi := rectangle_integrable_of_measurable_bounded _ hf a b c d 0 1 hab hcd
    (fun u hu v hv => idealVndfCellPower_unit_closed ax ay eta view heta hview u v (hc0.trans hv.1) (hv.2.trans hd1))
  have hm : IntervalIntegrable (fun u => idealVndfCellPower ax ay eta view u ((c+d)/2)) volume a b :=
    measurable_bounded_intervalIntegrable _ (hf.comp (measurable_id.prodMk measurable_const)) a b 0 1 hab
      (fun u hu => idealVndfCellPower_unit_closed ax ay eta view heta hview u ((c+d)/2) (by linarith) (by linarith))
  exact tensor_midpoint_integral_error _ a b c d su Mu Mv sv hab hcd hi.1 hi.2 hm htu htv

end MtlxSpec.Certified
