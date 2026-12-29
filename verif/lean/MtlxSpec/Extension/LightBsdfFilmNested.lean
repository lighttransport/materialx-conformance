import MtlxSpec.Extension.LightBsdfFilm

/-! EXT-SUPPORT: EXT-004 — finite low-index layer inside two bulk media. -/
namespace MtlxSpec.Extension.LightBsdfFilm
set_option autoImplicit false

/-- Scaling all indices by the same divisor preserves each Snell ratio
and scaling thickness inversely preserves the optical phase. -/
theorem nested_scale (n f d c l s : ℝ) (hs : 0 < s) :
    (n/s)/(f/s) = n/f ∧ (f/s)*(d*s)*c/l = f*d*c/l := by
  constructor
  · rw [div_div_div_cancel_right₀ hs.ne']
  · rw [show f/s*(d*s) = f*d by field_simp]

/-- In the propagating case the final factor is one. In the evanescent
case the cosh-scaled characteristic matrix gives a nonnegative factor. -/
theorem layer_gap (a b q2 cs sinc : ℝ) :
    ((a+b)*cs)^2 + ((q2+a*b)*sinc)^2 -
    (((a-b)*cs)^2 + ((q2-a*b)*sinc)^2) =
    4*a*b*(cs^2+q2*sinc^2) := by ring

noncomputable def layerPower (a b q2 cs sinc : ℝ) :=
  let den := ((a+b)*cs)^2 + ((q2+a*b)*sinc)^2
  if 0 < den then (((a-b)*cs)^2 + ((q2-a*b)*sinc)^2)/den else 1

theorem layer_reciprocal (a b q2 cs sinc : ℝ) :
    layerPower a b q2 cs sinc = layerPower b a q2 cs sinc := by
  unfold layerPower
  rw [mul_comm b a, add_comm b a, show b-a = -(a-b) by ring, neg_mul, neg_sq]

theorem layer_passive (a b q2 cs sinc : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 ≤ cs^2+q2*sinc^2) : layerPower a b q2 cs sinc ∈ Set.Icc (0:ℝ) 1 := by
  unfold layerPower
  dsimp
  split
  next hd =>
    refine ⟨by positivity, (div_le_one hd).2 ?_⟩
    apply sub_nonneg.mp
    rw [layer_gap]
    exact mul_nonneg (by positivity) h
  exact ⟨zero_le_one,le_rfl⟩

end MtlxSpec.Extension.LightBsdfFilm
