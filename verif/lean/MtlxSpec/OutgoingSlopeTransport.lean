import MtlxSpec.VndfMeasureTransport

/-! SPEC: MaterialX.PBRSpec.md L284-347, L572-590
Ideal reflection and regular Snell transmission in hemisphere slope charts.
-/

namespace MtlxSpec.Transport
open MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The upper-hemisphere half vector reconstructed from a transmitted direction. -/
noncomputable def reconstructTransmissionHalf (eta : ℝ) (view outgoing : Vec) : Vec :=
  let raw : Vec := fun i => view i + outgoing i / eta
  normalizedReal (fun i => raw i / raw 2)

theorem reconstructTransmissionHalf_transmitted (eta : ℝ) (view half : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hh : dot half half = 1) (hz : 0 < half 2)
    (hg : 0 ≤ 1 - eta^2 * (1 - (dot view half)^2)) :
    reconstructTransmissionHalf eta view (transmitted eta view half) = half := by
  have hcoeff : dot view half - snellRoot eta (dot view half) / eta ≠ 0 := by
    have hs := snellScale_ne_zero eta (dot view half) he he1 hg
    intro h
    apply hs
    unfold snellScale
    calc
      eta * dot view half - snellRoot eta (dot view half) =
          eta * (dot view half - snellRoot eta (dot view half) / eta) := by
        field_simp [he.ne']
      _ = 0 := by rw [h, mul_zero]
  have hraw : (fun i => refractedHalfRaw eta view half i / refractedHalfRaw eta view half 2) =
      (fun i => (1 / half 2) * half i) := by
    rw [refractedHalfRaw_eq eta view half he.ne']
    funext i
    dsimp only
    rw [mul_div_mul_left _ _ hcoeff, div_eq_inv_mul, one_div]
  change normalizedReal (fun i => refractedHalfRaw eta view half i /
    refractedHalfRaw eta view half 2) = half
  rw [hraw]
  have hn := dot_linear half half (1 / half 2) 0
  simp only [zero_mul, add_zero, mul_zero, zero_pow (by decide : (2 : Nat) ≠ 0),
    hh, mul_one] at hn
  funext i
  unfold normalizedReal
  rw [hn, Real.sqrt_sq (by positivity)]
  field_simp [hz.ne']

theorem transmitted_matched_index (view half : Vec) (hc : 0 ≤ dot view half) :
    transmitted 1 view half = fun i => -view i := by
  have hr : snellRoot 1 (dot view half) = dot view half := by
    unfold snellRoot
    rw [show (1 : ℝ) - 1^2 * (1 - (dot view half)^2) = (dot view half)^2 by ring]
    exact Real.sqrt_sq hc
  funext i
  simp [transmitted, snellScale, hr]

theorem normalizedReal_transmitted_eq (eta : ℝ) (view half : Vec)
    (hv : dot view view = 1) (hh : dot half half = 1)
    (hg : 0 ≤ 1 - eta^2 * (1 - (dot view half)^2)) :
    normalizedReal (transmitted eta view half) = transmitted eta view half := by
  funext i
  simp [normalizedReal, transmitted_unit eta view half hv hh hg]

/-- Regular Snell transport is injective on upper-hemisphere unit half vectors. -/
theorem transmitted_injOn_upper (eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) :
    Set.InjOn (transmitted eta view)
      {h : Vec | dot h h = 1 ∧ 0 < h 2 ∧ 0 ≤ 1 - eta^2 * (1 - (dot view h)^2)} := by
  intro h hh k hk hout
  obtain ⟨hhunit, hhz, hhdisc⟩ := hh
  obtain ⟨hkunit, hkz, hkdisc⟩ := hk
  calc
    h = reconstructTransmissionHalf eta view (transmitted eta view h) :=
      (reconstructTransmissionHalf_transmitted eta view h he he1 hhunit hhz hhdisc).symm
    _ = reconstructTransmissionHalf eta view (transmitted eta view k) := by rw [hout]
    _ = k := reconstructTransmissionHalf_transmitted eta view k he he1 hkunit hkz hkdisc

theorem transmitted_continuous (eta : ℝ) (view : Vec) :
    Continuous (transmitted eta view) := by
  unfold transmitted snellScale snellRoot dot
  fun_prop

/-- Snell's differential in an arbitrary half-vector tangent direction. -/
noncomputable def transmissionDifferential (eta : ℝ) (view half tangent : Vec) : Vec :=
  let c := dot view half
  let s := snellScale eta c
  fun i => s * tangent i + (-eta * s / snellRoot eta c) * dot view tangent * half i

theorem transmissionDifferential_curve (eta : ℝ) (view tangent : Vec) (curve : ℝ → Vec)
    (t : ℝ) (ht : HasDerivAt curve tangent t)
    (hg : 0 < 1 - eta^2 * (1 - (dot view (curve t))^2)) :
    HasDerivAt (fun u => transmitted eta view (curve u))
      (transmissionDifferential eta view (curve t) tangent) t := by
  have hc : HasDerivAt (fun u => dot view (curve u)) (dot view tangent) t := by
    unfold dot
    exact (((hasDerivAt_pi.mp ht 0).const_mul (view 0)).add
      ((hasDerivAt_pi.mp ht 1).const_mul (view 1))).add
      ((hasDerivAt_pi.mp ht 2).const_mul (view 2))
  have hs := (snellScale_hasDerivAt eta _ hg).comp t hc
  apply hasDerivAt_pi.mpr
  intro i
  convert (hs.mul (hasDerivAt_pi.mp ht i)).sub_const (eta * view i) using 1
  · rfl
  · simp only [transmissionDifferential, Function.comp_apply]
    ring

private theorem transmissionDifferential_dot (eta : ℝ) (v h x y : Vec)
    (hh : dot h h = 1) (hx : dot x h = 0) (hy : dot y h = 0) :
    dot (transmissionDifferential eta v h x) (transmissionDifferential eta v h y) =
      (snellScale eta (dot v h))^2 * dot x y +
      (-eta * snellScale eta (dot v h) / snellRoot eta (dot v h))^2 *
        dot v x * dot v y := by
  let s := snellScale eta (dot v h)
  let d := -eta * s / snellRoot eta (dot v h)
  have hxy :
      dot (transmissionDifferential eta v h x) (transmissionDifferential eta v h y) =
        s^2 * dot x y + s * d * dot v y * dot x h +
        s * d * dot v x * dot h y + d^2 * dot v x * dot v y * dot h h := by
    change dot (fun i => s * x i + d * dot v x * h i)
      (fun i => s * y i + d * dot v y * h i) = _
    unfold dot
    ring
  rw [hxy, hh, hx, dot_comm h y, hy]
  ring

/-- Lower-hemisphere outgoing slopes use the antipodal positive-Z chart. -/
noncomputable def transmissionOutgoingSlope (eta : ℝ) (view : Vec) (q : ℝ × ℝ) : ℝ × ℝ :=
  halfSlope (fun i => -transmitted eta view (slopeHalf q) i)

theorem transmissionOutgoingSlope_injOn (eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1) :
    Set.InjOn (transmissionOutgoingSlope eta view)
      {q : ℝ × ℝ | dot (slopeHalf q) (slopeHalf q) = 1 ∧ 0 < slopeHalf q 2 ∧
        0 ≤ 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
        transmitted eta view (slopeHalf q) 2 < 0} := by
  intro q hq p hp hqp
  have hneg (w : Vec) (hw : dot w w = 1) : dot (fun i => -w i) (fun i => -w i) = 1 := by
    have hd : dot (fun i => -w i) (fun i => -w i) = dot w w := by unfold dot; ring
    exact hd.trans hw
  obtain ⟨hqu, hqz, hqd, hqo⟩ := hq
  obtain ⟨hpu, hpz, hpd, hpo⟩ := hp
  have hout := halfSlope_injOn
    ⟨hneg _ (transmitted_unit eta view (slopeHalf q) hv hqu hqd), neg_pos.mpr hqo⟩
    ⟨hneg _ (transmitted_unit eta view (slopeHalf p) hv hpu hpd), neg_pos.mpr hpo⟩ hqp
  have ht : transmitted eta view (slopeHalf q) = transmitted eta view (slopeHalf p) := by
    funext i
    exact neg_injective (congrFun hout i)
  have hh := transmitted_injOn_upper eta view he he1 ⟨hqu, hqz, hqd⟩ ⟨hpu, hpz, hpd⟩ ht
  simpa only [halfSlope_slopeHalf] using congrArg halfSlope hh

private theorem slopeHalf_coord_differentiableAt (q : ℝ × ℝ) (i : Fin 3) :
    DifferentiableAt ℝ (fun p => slopeHalf p i) q := by
  let length : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 * p.1 + p.2 * p.2 + 1 * 1)
  have hpos : 0 < q.1 * q.1 + q.2 * q.2 + 1 * 1 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  have hd : DifferentiableAt ℝ length q := by
    unfold length
    fun_prop (disch := exact hpos.ne')
  have hz : length q ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1) q := by fun_prop
  have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.2) q := by fun_prop
  have hone : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) q := by fun_prop
  have hrecip := hd.inv hz
  fin_cases i
  · change DifferentiableAt ℝ (fun p => p.1 / length p) q
    rw [show (fun p : ℝ × ℝ => p.1 / length p) =
      (fun p : ℝ × ℝ => p.1) * length⁻¹ by funext p; exact div_eq_mul_inv _ _]
    exact hfst.mul hrecip
  · change DifferentiableAt ℝ (fun p => p.2 / length p) q
    rw [show (fun p : ℝ × ℝ => p.2 / length p) =
      (fun p : ℝ × ℝ => p.2) * length⁻¹ by funext p; exact div_eq_mul_inv _ _]
    exact hsnd.mul hrecip
  · change DifferentiableAt ℝ (fun p => 1 / length p) q
    rw [show (fun p : ℝ × ℝ => (1 : ℝ) / length p) =
      (fun p : ℝ × ℝ => (1 : ℝ)) * length⁻¹ by funext p; exact div_eq_mul_inv _ _]
    exact hone.mul hrecip

theorem transmissionOutgoingSlope_differentiableAt (eta : ℝ) (view : Vec) (q : ℝ × ℝ)
    (hg : 0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2))
    (hz : transmitted eta view (slopeHalf q) 2 < 0) :
    DifferentiableAt ℝ (transmissionOutgoingSlope eta view) q := by
  have hc : DifferentiableAt ℝ (fun p => dot view (slopeHalf p)) q := by
    unfold dot
    exact (((slopeHalf_coord_differentiableAt q 0).const_mul (view 0)).add
      ((slopeHalf_coord_differentiableAt q 1).const_mul (view 1))).add
      ((slopeHalf_coord_differentiableAt q 2).const_mul (view 2))
  have hn (i : Fin 3) :
      DifferentiableAt ℝ (fun p => -transmitted eta view (slopeHalf p) i) q := by
    have hs := (snellScale_hasDerivAt eta _ hg).differentiableAt.comp q hc
    exact ((hs.mul (slopeHalf_coord_differentiableAt q i)).sub_const (eta * view i)).neg
  have hden : (fun p => -transmitted eta view (slopeHalf p) 2) q ≠ 0 :=
    (neg_pos.mpr hz).ne'
  have hi := (hn 2).inv hden
  change DifferentiableAt ℝ (fun p : ℝ × ℝ =>
    (-transmitted eta view (slopeHalf p) 0 / -transmitted eta view (slopeHalf p) 2,
     -transmitted eta view (slopeHalf p) 1 / -transmitted eta view (slopeHalf p) 2)) q
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    ((hn 0).mul hi).prodMk ((hn 1).mul hi)

theorem transmissionOutgoingSlope_changeVariables (eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hregular : ∀ q ∈ s, dot (slopeHalf q) (slopeHalf q) = 1 ∧ 0 < slopeHalf q 2 ∧
      0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
      transmitted eta view (slopeHalf q) 2 < 0)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ p in transmissionOutgoingSlope eta view '' s, g p =
      ∫⁻ q in s, ENNReal.ofReal |(fderiv ℝ (transmissionOutgoingSlope eta view) q).det| *
        g (transmissionOutgoingSlope eta view q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ))) hs
  · intro q hq
    obtain ⟨_, _, hd, hz⟩ := hregular q hq
    exact (transmissionOutgoingSlope_differentiableAt eta view q hd hz).hasFDerivAt.hasFDerivWithinAt
  · apply (transmissionOutgoingSlope_injOn eta view he he1 hv).mono
    intro q hq
    obtain ⟨hu, hp, hd, hz⟩ := hregular q hq
    exact ⟨hu, hp, hd.le, hz⟩

theorem transmissionDifferential_tangent (eta : ℝ) (v h x : Vec)
    (hh : dot h h = 1) (hx : dot x h = 0)
    (hg : 0 < 1 - eta^2 * (1 - (dot v h)^2)) :
    dot (transmitted eta v h) (transmissionDifferential eta v h x) = 0 := by
  let s := snellScale eta (dot v h)
  let r := snellRoot eta (dot v h)
  let d := -eta * s / r
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have hdot : dot (transmitted eta v h) (transmissionDifferential eta v h x) =
      s^2 * dot x h + s * d * dot v x * dot h h -
      eta * s * dot v x - eta * d * dot v x * dot v h := by
    change dot (fun i => s * h i - eta * v i)
      (fun i => s * x i + d * dot v x * h i) = _
    unfold dot
    ring
  rw [hdot, hh, hx]
  have hs : s - eta * dot v h = -r := by
    dsimp only [s, r, snellScale]
    ring
  calc
    _ = dot v x * (d * (s - eta * dot v h) - eta * s) := by ring
    _ = 0 := by rw [hs]; dsimp only [d]; field_simp [hr]; ring

theorem outgoingSlopeDifferential_abs_det (w x y : Vec) (hw : dot w w = 1)
    (hx : dot w x = 0) (hy : dot w y = 0) (hz : w 2 ≠ 0) :
    |slopeDet (slopeDifferential 1 1 w x) (slopeDifferential 1 1 w y)| =
      Real.sqrt (tangentGram x y) / |w 2|^3 := by
  have hg : (detThree w x y)^2 = tangentGram x y := by
    rw [detThree_sq_gram, hw, hx, hy]
    simp [tangentGram]
  rw [slopeDifferential_det 1 1 w x y hz, abs_div, abs_pow, ← hg,
    Real.sqrt_sq_eq_abs]
  simp

private theorem transmissionOutgoingSlope_eq_scaledRawSlope (eta : ℝ) (v : Vec) (p : ℝ × ℝ) :
    transmissionOutgoingSlope eta v p = scaledRawSlope 1 1 (transmitted eta v (slopeHalf p)) := by
  simp [transmissionOutgoingSlope, halfSlope, scaledRawSlope]

theorem transmissionOutgoingSlope_x_deriv (eta : ℝ) (v : Vec) (q : ℝ × ℝ)
    (hg : 0 < 1 - eta^2 * (1 - (dot v (slopeHalf q))^2))
    (hz : transmitted eta v (slopeHalf q) 2 < 0) :
    HasDerivAt (fun u => transmissionOutgoingSlope eta v (u, q.2))
      (slopeDifferential 1 1 (transmitted eta v (slopeHalf q))
        (transmissionDifferential eta v (slopeHalf q)
          (normalizationDifferential ![q.1, q.2, 1] ![1, 0, 0]))) q.1 := by
  let raw : ℝ → Vec := fun u => ![u, q.2, 1]
  have hr : HasDerivAt raw ![1, 0, 0] q.1 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id q.1
    · exact hasDerivAt_const q.1 q.2
    · exact hasDerivAt_const q.1 1
  have hn := normalizedReal_curve_deriv raw _ q.1 hr (dot_self_pos_of_z _ (by simp [raw]))
  have ht := transmissionDifferential_curve eta v _ _ q.1 hn hg
  simp only [transmissionOutgoingSlope_eq_scaledRawSlope]
  exact scaledRawSlope_curve_deriv 1 1 _ _ q.1 ht hz.ne

theorem transmissionOutgoingSlope_y_deriv (eta : ℝ) (v : Vec) (q : ℝ × ℝ)
    (hg : 0 < 1 - eta^2 * (1 - (dot v (slopeHalf q))^2))
    (hz : transmitted eta v (slopeHalf q) 2 < 0) :
    HasDerivAt (fun u => transmissionOutgoingSlope eta v (q.1, u))
      (slopeDifferential 1 1 (transmitted eta v (slopeHalf q))
        (transmissionDifferential eta v (slopeHalf q)
          (normalizationDifferential ![q.1, q.2, 1] ![0, 1, 0]))) q.2 := by
  let raw : ℝ → Vec := fun u => ![q.1, u, 1]
  have hr : HasDerivAt raw ![0, 1, 0] q.2 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const q.2 q.1
    · exact hasDerivAt_id q.2
    · exact hasDerivAt_const q.2 1
  have hn := normalizedReal_curve_deriv raw _ q.2 hr (dot_self_pos_of_z _ (by simp [raw]))
  have ht := transmissionDifferential_curve eta v _ _ q.2 hn hg
  simp only [transmissionOutgoingSlope_eq_scaledRawSlope]
  exact scaledRawSlope_curve_deriv 1 1 _ _ q.2 ht hz.ne

theorem transmissionOutgoingSlope_det (eta : ℝ) (v : Vec) (q : ℝ × ℝ)
    (hg : 0 < 1 - eta^2 * (1 - (dot v (slopeHalf q))^2))
    (hz : transmitted eta v (slopeHalf q) 2 < 0) :
    (fderiv ℝ (transmissionOutgoingSlope eta v) q).det =
      slopeDet
        (slopeDifferential 1 1 (transmitted eta v (slopeHalf q))
          (transmissionDifferential eta v (slopeHalf q)
            (normalizationDifferential ![q.1, q.2, 1] ![1, 0, 0])))
        (slopeDifferential 1 1 (transmitted eta v (slopeHalf q))
          (transmissionDifferential eta v (slopeHalf q)
            (normalizationDifferential ![q.1, q.2, 1] ![0, 1, 0]))) := by
  let f := fderiv ℝ (transmissionOutgoingSlope eta v) q
  let x := f (1, 0)
  let y := f (0, 1)
  have hf := (transmissionOutgoingSlope_differentiableAt eta v q hg hz).hasFDerivAt
  have hx := hf.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hy := hf.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  rw [(transmissionOutgoingSlope_x_deriv eta v q hg hz).unique hx,
    (transmissionOutgoingSlope_y_deriv eta v q hg hz).unique hy]
  change f.det = slopeDet x y
  let L := (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![x.1, y.1; x.2, y.2]).toContinuousLinearMap
  have he : f = L := by
    apply ContinuousLinearMap.ext
    intro p
    have hL : L p = p.1 • x + p.2 • y := by
      unfold L
      rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
      ext <;> simp [mul_comm]
    rw [hL]
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    nth_rw 1 [hp]
    simp only [map_add, map_smul]
    rfl
  rw [he]
  simp [L, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    slopeDet, mul_comm]

/-- The component of the view in the half-vector tangent plane has the
two-dimensional Gram identity for any tangent columns. -/
theorem tangent_view_gram (v h x y : Vec) (hv : dot v v = 1) (hh : dot h h = 1)
    (hx : dot x h = 0) (hy : dot y h = 0) :
    dot x x * (dot v y)^2 + dot y y * (dot v x)^2 -
      2 * dot x y * dot v x * dot v y = (1 - (dot v h)^2) * tangentGram x y := by
  let u : Vec := fun i => v i - dot v h * h i
  have hproj (z : Vec) : dot u z = dot v z - dot v h * dot h z := by
    unfold u dot
    ring
  have hhu : dot h u = 0 := by rw [dot_comm h u, hproj, hh]; ring
  have hd :
      dot h h * detThree u x y = dot h u * detThree h x y -
        dot h x * detThree h u y + dot h y * detThree h u x := by
    unfold dot detThree
    ring
  rw [hh, hhu, dot_comm h x, dot_comm h y, hx, hy] at hd
  have hzero : detThree u x y = 0 := by simpa using hd
  have hu : dot u u = 1 - (dot v h)^2 := by
    rw [hproj u, hhu, dot_comm v u, hproj v, hv, dot_comm h v]
    ring
  have hux : dot u x = dot v x := by rw [hproj, dot_comm h x, hx]; ring
  have huy : dot u y = dot v y := by rw [hproj, dot_comm h y, hy]; ring
  have hg := detThree_sq_gram u x y
  rw [hzero, hu, hux, huy] at hg
  unfold tangentGram
  linear_combination hg

theorem transmissionDifferential_area_mul (eta : ℝ) (v h x y : Vec)
    (hv : dot v v = 1) (hh : dot h h = 1) (hx : dot x h = 0) (hy : dot y h = 0)
    (hg : 0 < 1 - eta^2 * (1 - (dot v h)^2)) :
    Real.sqrt (tangentGram (transmissionDifferential eta v h x)
      (transmissionDifferential eta v h y)) =
      ((snellScale eta (dot v h))^2 / snellRoot eta (dot v h)) *
        Real.sqrt (tangentGram x y) := by
  let s := snellScale eta (dot v h)
  let r := snellRoot eta (dot v h)
  let d := -eta * s / r
  have hr : 0 < r := Real.sqrt_pos.mpr hg
  have hcoeff : s^4 + s^2 * d^2 * (1 - (dot v h)^2) = (s^2 / r)^2 := by
    dsimp only [d]
    field_simp [hr.ne']
    linear_combination s^4 * snellRoot_sq eta (dot v h) hg.le
  have hgram : tangentGram (transmissionDifferential eta v h x)
      (transmissionDifferential eta v h y) = (s^2 / r)^2 * tangentGram x y := by
    rw [tangentGram, transmissionDifferential_dot eta v h x x hh hx hx,
      transmissionDifferential_dot eta v h y y hh hy hy,
      transmissionDifferential_dot eta v h x y hh hx hy]
    change (s^2 * dot x x + d^2 * dot v x * dot v x) *
      (s^2 * dot y y + d^2 * dot v y * dot v y) -
      (s^2 * dot x y + d^2 * dot v x * dot v y)^2 = (s^2 / r)^2 * tangentGram x y
    rw [← hcoeff]
    have ht := tangent_view_gram v h x y hv hh hx hy
    unfold tangentGram at ht ⊢
    linear_combination s^2 * d^2 * ht
  rw [hgram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (sq_nonneg _) hr.le)]

private theorem normalizationDifferential_tangent (r x : Vec) (hr : 0 < dot r r) :
    dot (normalizationDifferential r x) (normalizedReal r) = 0 := by
  let len := Real.sqrt (dot r r)
  have hlen : 0 < len := Real.sqrt_pos.mpr hr
  have heq : dot (normalizationDifferential r x) (normalizedReal r) =
      dot r x / len^2 - dot r r * dot r x / len^4 := by
    change dot (fun i => x i / len - r i * dot r x / len^3) (fun i => r i / len) = _
    unfold dot
    ring
  rw [heq, ← Real.sq_sqrt hr.le]
  change dot r x / len^2 - len^2 * dot r x / len^4 = 0
  field_simp [hlen.ne']
  ring

private theorem slopeHalf_chart_area (q : ℝ × ℝ) :
    Real.sqrt (tangentGram (normalizationDifferential ![q.1, q.2, 1] ![1, 0, 0])
      (normalizationDifferential ![q.1, q.2, 1] ![0, 1, 0])) = (slopeHalf q 2)^3 := by
  let r : Vec := ![q.1, q.2, 1]
  let len := Real.sqrt (dot r r)
  have hr : 0 < dot r r := dot_self_pos_of_z r (by simp [r])
  have hlen : 0 < len := Real.sqrt_pos.mpr hr
  have hd : detThree r ![1, 0, 0] ![0, 1, 0] = 1 := by simp [detThree, r]
  change Real.sqrt (tangentGram (normalizationDifferential r ![1, 0, 0])
    (normalizationDifferential r ![0, 1, 0])) = (1 / len)^3
  rw [normalizationDifferential_gram r _ _ hr, hd]
  change Real.sqrt ((1 : ℝ)^2 / len^6) = (1 / len)^3
  have he : (1 : ℝ)^2 / len^6 = ((1 / len)^3)^2 := by field_simp
  rw [he, Real.sqrt_sq (by positivity)]

theorem transmissionOutgoingSlope_abs_det (eta : ℝ) (v : Vec) (q : ℝ × ℝ)
    (hv : dot v v = 1)
    (hg : 0 < 1 - eta^2 * (1 - (dot v (slopeHalf q))^2))
    (hz : transmitted eta v (slopeHalf q) 2 < 0) :
    |(fderiv ℝ (transmissionOutgoingSlope eta v) q).det| =
      ((snellScale eta (dot v (slopeHalf q)))^2 / snellRoot eta (dot v (slopeHalf q))) *
        (slopeHalf q 2)^3 / |transmitted eta v (slopeHalf q) 2|^3 := by
  let r : Vec := ![q.1, q.2, 1]
  let x := normalizationDifferential r ![1, 0, 0]
  let y := normalizationDifferential r ![0, 1, 0]
  let h := slopeHalf q
  let w := transmitted eta v h
  have hr : 0 < dot r r := dot_self_pos_of_z r (by simp [r])
  have hh : dot h h = 1 := normalizedReal_unit r hr
  have hx : dot x h = 0 := normalizationDifferential_tangent r _ hr
  have hy : dot y h = 0 := normalizationDifferential_tangent r _ hr
  have hw := transmitted_unit eta v h hv hh hg.le
  have hxw := transmissionDifferential_tangent eta v h x hh hx hg
  have hyw := transmissionDifferential_tangent eta v h y hh hy hg
  rw [transmissionOutgoingSlope_det eta v q hg hz]
  change |slopeDet (slopeDifferential 1 1 w (transmissionDifferential eta v h x))
    (slopeDifferential 1 1 w (transmissionDifferential eta v h y))| = _
  rw [outgoingSlopeDifferential_abs_det w _ _ hw hxw hyw hz.ne,
    transmissionDifferential_area_mul eta v h x y hv hh hx hy hg]
  exact congrArg (fun u : ℝ => (snellScale eta (dot v h))^2 /
    snellRoot eta (dot v h) * u / |w 2|^3) (slopeHalf_chart_area q)

/-- Solid-angle pullback in slope coordinates for the regular transmission branch. -/
theorem transmissionOutgoingSlope_solidAngle (eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s)
    (hregular : ∀ q ∈ s, dot (slopeHalf q) (slopeHalf q) = 1 ∧ 0 < slopeHalf q 2 ∧
      0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
      transmitted eta view (slopeHalf q) 2 < 0)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ p in transmissionOutgoingSlope eta view '' s,
      ENNReal.ofReal ((slopeHalf p 2)^3) * g p =
    ∫⁻ q in s, ENNReal.ofReal
        (((snellScale eta (dot view (slopeHalf q)))^2 / snellRoot eta (dot view (slopeHalf q))) *
          (slopeHalf q 2)^3) * g (transmissionOutgoingSlope eta view q) := by
  rw [transmissionOutgoingSlope_changeVariables eta view he he1 hv s hs hregular]
  apply setLIntegral_congr_fun hs
  intro q hq
  obtain ⟨hu, hz, hd, hout⟩ := hregular q hq
  let w := transmitted eta view (slopeHalf q)
  have hw := transmitted_unit eta view (slopeHalf q) hv hu hd.le
  have hneg : dot (fun i => -w i) (fun i => -w i) = 1 := by
    calc
      _ = dot w w := by unfold dot; ring
      _ = 1 := hw
  have hc : slopeHalf (transmissionOutgoingSlope eta view q) 2 = |w 2| := by
    unfold transmissionOutgoingSlope
    change slopeHalf (halfSlope (fun i => -w i)) 2 = |w 2|
    rw [slopeHalf_halfSlope _ hneg (neg_pos.mpr hout), abs_of_neg hout]
  have hdet := transmissionOutgoingSlope_abs_det eta view q hv hd hout
  dsimp only
  rw [hc, hdet, ← mul_assoc, ← ENNReal.ofReal_mul]
  · congr 2
    change _ / |w 2|^3 * |w 2|^3 = _
    exact div_mul_cancel₀ _ (pow_ne_zero _ (abs_pos.mpr hout.ne).ne')
  · exact div_nonneg (mul_nonneg
      (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hz.le _))
      (pow_nonneg (abs_nonneg _) _)

def regularTransmissionSlopes (eta : ℝ) (view : Vec) : Set (ℝ × ℝ) :=
  {q | 0 < dot view (slopeHalf q) ∧
    0 < 1 - eta^2 * (1 - (dot view (slopeHalf q))^2) ∧
    transmitted eta view (slopeHalf q) 2 < 0}

theorem regularTransmissionSlopes_measurable (eta : ℝ) (view : Vec) :
    MeasurableSet (regularTransmissionSlopes eta view) := by
  have hh : Measurable slopeHalf :=
    measurable_pi_iff.mpr (fun i =>
      (show Continuous (fun q => slopeHalf q i) from
        continuous_iff_continuousAt.mpr fun q =>
          (slopeHalf_coord_differentiableAt q i).continuousAt).measurable)
  have hc : Measurable (fun q => dot view (slopeHalf q)) := by
    have hd : Measurable (dot view) := by unfold dot; fun_prop
    exact hd.comp hh
  have hg : Measurable (fun q => 1 - eta^2 * (1 - (dot view (slopeHalf q))^2)) := by
    fun_prop
  have hz : Measurable (fun q => transmitted eta view (slopeHalf q) 2) :=
    (measurable_pi_apply 2).comp ((transmitted_continuous eta view).measurable.comp hh)
  exact (measurableSet_lt measurable_const hc).inter
    ((measurableSet_lt measurable_const hg).inter (measurableSet_lt hz measurable_const))

def regularReflectionSlopes (view : Vec) : Set (ℝ × ℝ) :=
  {q | 0 < dot view (slopeHalf q) ∧ 0 < reflected view (slopeHalf q) 2}

noncomputable def reflectionOutgoingSlope (view : Vec) (q : ℝ × ℝ) : ℝ × ℝ :=
  halfSlope (reflected view (slopeHalf q))

theorem reflectionOutgoingSlope_bijOn (view : Vec) (hv : dot view view = 1)
    (hvz : 0 < view 2) :
    Set.BijOn (reflectionOutgoingSlope view) (regularReflectionSlopes view) Set.univ := by
  have hnorm (q : ℝ × ℝ) : dot (slopeHalf q) (slopeHalf q) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hz (q : ℝ × ℝ) : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro q hq p hp hqp
    have hw := halfSlope_injOn ⟨reflected_unit view _ hv (hnorm q), hq.2⟩
      ⟨reflected_unit view _ hv (hnorm p), hp.2⟩ hqp
    have hh := congrArg (capHalf view) hw
    rw [reflected_capHalf_inverse view _ ⟨hnorm q, hz q, hq.1⟩,
      reflected_capHalf_inverse view _ ⟨hnorm p, hz p, hp.1⟩] at hh
    simpa only [halfSlope_slopeHalf] using congrArg halfSlope hh
  · intro p _
    have hp : capDomain view (slopeHalf p) := ⟨hnorm p, by linarith [hz p]⟩
    let h := capHalf view (slopeHalf p)
    have hh := capHalf_mem_visible view _ hv hp
    have hw : reflected view h = slopeHalf p := capHalf_reflection_inverse view _ hv hp
    refine ⟨halfSlope h, ?_, ?_⟩
    · change 0 < dot view (slopeHalf (halfSlope h)) ∧ 0 < reflected view (slopeHalf (halfSlope h)) 2
      rw [slopeHalf_halfSlope h hh.1 hh.2.1, hw]
      exact ⟨hh.2.2, hz p⟩
    · simp only [reflectionOutgoingSlope, slopeHalf_halfSlope h hh.1 hh.2.1, hw, halfSlope_slopeHalf]

theorem regularReflectionSlopes_measurable (view : Vec) :
    MeasurableSet (regularReflectionSlopes view) := by
  have hh : Measurable slopeHalf :=
    measurable_pi_iff.mpr (fun i =>
      (show Continuous (fun q => slopeHalf q i) from
        continuous_iff_continuousAt.mpr fun q =>
          (slopeHalf_coord_differentiableAt q i).continuousAt).measurable)
  have hc : Measurable (fun q => dot view (slopeHalf q)) := by
    have hd : Measurable (dot view) := by unfold dot; fun_prop
    exact hd.comp hh
  have hz : Measurable (fun q => reflected view (slopeHalf q) 2) := by
    unfold reflected
    fun_prop
  exact (measurableSet_lt measurable_const hc).inter (measurableSet_lt measurable_const hz)

theorem reflectionOutgoingSlope_differentiableAt (view : Vec) (q : ℝ × ℝ)
    (hz : 0 < reflected view (slopeHalf q) 2) :
    DifferentiableAt ℝ (reflectionOutgoingSlope view) q := by
  have hc : DifferentiableAt ℝ (fun p => dot view (slopeHalf p)) q := by
    unfold dot
    exact (((slopeHalf_coord_differentiableAt q 0).const_mul (view 0)).add
      ((slopeHalf_coord_differentiableAt q 1).const_mul (view 1))).add
      ((slopeHalf_coord_differentiableAt q 2).const_mul (view 2))
  have hn (i : Fin 3) : DifferentiableAt ℝ (fun p => reflected view (slopeHalf p) i) q :=
    ((hc.const_mul 2).mul (slopeHalf_coord_differentiableAt q i)).sub_const (view i)
  have hi := (hn 2).inv hz.ne'
  change DifferentiableAt ℝ (fun p : ℝ × ℝ =>
    (reflected view (slopeHalf p) 0 / reflected view (slopeHalf p) 2,
     reflected view (slopeHalf p) 1 / reflected view (slopeHalf p) 2)) q
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    ((hn 0).mul hi).prodMk ((hn 1).mul hi)

theorem reflectionOutgoingSlope_changeVariables (view : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (g : (ℝ × ℝ) → ℝ≥0∞) :
    ∫⁻ p, g p = ∫⁻ q in regularReflectionSlopes view,
      ENNReal.ofReal |(fderiv ℝ (reflectionOutgoingSlope view) q).det| *
        g (reflectionOutgoingSlope view q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hb := reflectionOutgoingSlope_bijOn view hv hvz
  have him : reflectionOutgoingSlope view '' regularReflectionSlopes view = Set.univ :=
    Set.Subset.antisymm hb.mapsTo.image_subset hb.surjOn
  calc
    _ = ∫⁻ p in reflectionOutgoingSlope view '' regularReflectionSlopes view, g p := by
      rw [him, Measure.restrict_univ]
    _ = _ := ?_
  apply lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ)))
    (regularReflectionSlopes_measurable view) _ hb.injOn
  intro q hq
  exact (reflectionOutgoingSlope_differentiableAt view q hq.2).hasFDerivAt.hasFDerivWithinAt

private theorem reflectionDifferential_dot (v h x y : Vec)
    (hh : dot h h = 1) (hx : dot x h = 0) (hy : dot y h = 0) :
    dot (reflectionDifferential v h x) (reflectionDifferential v h y) =
      (2 * dot v h)^2 * dot x y + 4 * dot v x * dot v y := by
  have he : dot (reflectionDifferential v h x) (reflectionDifferential v h y) =
      (2 * dot v h)^2 * dot x y + 4 * dot v x * dot v y * dot h h +
      4 * dot v h * (dot v x * dot h y + dot v y * dot x h) := by
    unfold reflectionDifferential dot
    ring
  rw [he, hh, dot_comm h y, hx, hy]
  ring

theorem reflectionDifferential_area_mul (v h x y : Vec)
    (hv : dot v v = 1) (hh : dot h h = 1) (hx : dot x h = 0) (hy : dot y h = 0)
    (hc : 0 ≤ dot v h) :
    Real.sqrt (tangentGram (reflectionDifferential v h x)
      (reflectionDifferential v h y)) =
      (4 * dot v h) * Real.sqrt (tangentGram x y) := by
  have hg : tangentGram (reflectionDifferential v h x) (reflectionDifferential v h y) =
      (4 * dot v h)^2 * tangentGram x y := by
    rw [tangentGram, reflectionDifferential_dot v h x x hh hx hx,
      reflectionDifferential_dot v h y y hh hy hy,
      reflectionDifferential_dot v h x y hh hx hy]
    have ht := tangent_view_gram v h x y hv hh hx hy
    unfold tangentGram at ht ⊢
    linear_combination (16 * (dot v h)^2) * ht
  rw [hg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem reflectionDifferential_tangent (v h x : Vec) (hh : dot h h = 1) (hx : dot x h = 0) :
    dot (reflected v h) (reflectionDifferential v h x) = 0 := by
  have he : dot (reflected v h) (reflectionDifferential v h x) =
      (2 * dot v h)^2 * dot x h + 4 * dot v h * dot v x * dot h h -
        4 * dot v h * dot v x := by
    unfold reflectionDifferential reflected dot
    ring
  rw [he, hh, hx]
  ring

private theorem reflected_curve_deriv (view tangent : Vec) (curve : ℝ → Vec)
    (t : ℝ) (ht : HasDerivAt curve tangent t) :
    HasDerivAt (fun u => reflected view (curve u))
      (reflectionDifferential view (curve t) tangent) t := by
  have hc : HasDerivAt (fun u => dot view (curve u)) (dot view tangent) t := by
    unfold dot
    exact (((hasDerivAt_pi.mp ht 0).const_mul (view 0)).add
      ((hasDerivAt_pi.mp ht 1).const_mul (view 1))).add
      ((hasDerivAt_pi.mp ht 2).const_mul (view 2))
  apply hasDerivAt_pi.mpr
  intro i
  convert ((hc.const_mul 2).mul (hasDerivAt_pi.mp ht i)).sub_const (view i) using 1
  · rfl
  · simp only [reflectionDifferential]

private theorem reflectionOutgoingSlope_eq_scaledRawSlope (v : Vec) (p : ℝ × ℝ) :
    reflectionOutgoingSlope v p = scaledRawSlope 1 1 (reflected v (slopeHalf p)) := by
  simp [reflectionOutgoingSlope, halfSlope, scaledRawSlope]

theorem reflectionOutgoingSlope_x_deriv (v : Vec) (q : ℝ × ℝ)
    (hz : 0 < reflected v (slopeHalf q) 2) :
    HasDerivAt (fun u => reflectionOutgoingSlope v (u, q.2))
      (slopeDifferential 1 1 (reflected v (slopeHalf q))
        (reflectionDifferential v (slopeHalf q)
          (normalizationDifferential ![q.1, q.2, 1] ![1, 0, 0]))) q.1 := by
  let raw : ℝ → Vec := fun u => ![u, q.2, 1]
  have hr : HasDerivAt raw ![1, 0, 0] q.1 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id q.1
    · exact hasDerivAt_const q.1 q.2
    · exact hasDerivAt_const q.1 1
  have hn := normalizedReal_curve_deriv raw _ q.1 hr (dot_self_pos_of_z _ (by simp [raw]))
  have ht := reflected_curve_deriv v _ _ q.1 hn
  simp only [reflectionOutgoingSlope_eq_scaledRawSlope]
  exact scaledRawSlope_curve_deriv 1 1 _ _ q.1 ht hz.ne'

theorem reflectionOutgoingSlope_y_deriv (v : Vec) (q : ℝ × ℝ)
    (hz : 0 < reflected v (slopeHalf q) 2) :
    HasDerivAt (fun u => reflectionOutgoingSlope v (q.1, u))
      (slopeDifferential 1 1 (reflected v (slopeHalf q))
        (reflectionDifferential v (slopeHalf q)
          (normalizationDifferential ![q.1, q.2, 1] ![0, 1, 0]))) q.2 := by
  let raw : ℝ → Vec := fun u => ![q.1, u, 1]
  have hr : HasDerivAt raw ![0, 1, 0] q.2 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const q.2 q.1
    · exact hasDerivAt_id q.2
    · exact hasDerivAt_const q.2 1
  have hn := normalizedReal_curve_deriv raw _ q.2 hr (dot_self_pos_of_z _ (by simp [raw]))
  have ht := reflected_curve_deriv v _ _ q.2 hn
  simp only [reflectionOutgoingSlope_eq_scaledRawSlope]
  exact scaledRawSlope_curve_deriv 1 1 _ _ q.2 ht hz.ne'

theorem reflectionOutgoingSlope_det (v : Vec) (q : ℝ × ℝ)
    (hz : 0 < reflected v (slopeHalf q) 2) :
    (fderiv ℝ (reflectionOutgoingSlope v) q).det =
      slopeDet
        (slopeDifferential 1 1 (reflected v (slopeHalf q))
          (reflectionDifferential v (slopeHalf q)
            (normalizationDifferential ![q.1, q.2, 1] ![1, 0, 0])))
        (slopeDifferential 1 1 (reflected v (slopeHalf q))
          (reflectionDifferential v (slopeHalf q)
            (normalizationDifferential ![q.1, q.2, 1] ![0, 1, 0]))) := by
  let f := fderiv ℝ (reflectionOutgoingSlope v) q
  let x := f (1, 0)
  let y := f (0, 1)
  have hf := (reflectionOutgoingSlope_differentiableAt v q hz).hasFDerivAt
  have hx := hf.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hy := hf.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  rw [(reflectionOutgoingSlope_x_deriv v q hz).unique hx,
    (reflectionOutgoingSlope_y_deriv v q hz).unique hy]
  change f.det = slopeDet x y
  let L := (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![x.1, y.1; x.2, y.2]).toContinuousLinearMap
  have he : f = L := by
    apply ContinuousLinearMap.ext
    intro p
    have hL : L p = p.1 • x + p.2 • y := by
      unfold L
      rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
      ext <;> simp [mul_comm]
    rw [hL]
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    nth_rw 1 [hp]
    simp only [map_add, map_smul]
    rfl
  rw [he]
  simp [L, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of,
    slopeDet, mul_comm]

theorem reflectionOutgoingSlope_abs_det (v : Vec) (q : ℝ × ℝ)
    (hv : dot v v = 1)
    (hc : 0 < dot v (slopeHalf q))
    (hz : 0 < reflected v (slopeHalf q) 2) :
    |(fderiv ℝ (reflectionOutgoingSlope v) q).det| =
      (4 * dot v (slopeHalf q)) *
        (slopeHalf q 2)^3 / |reflected v (slopeHalf q) 2|^3 := by
  let r : Vec := ![q.1, q.2, 1]
  let x := normalizationDifferential r ![1, 0, 0]
  let y := normalizationDifferential r ![0, 1, 0]
  let h := slopeHalf q
  let w := reflected v h
  have hr : 0 < dot r r := dot_self_pos_of_z r (by simp [r])
  have hh : dot h h = 1 := normalizedReal_unit r hr
  have hx : dot x h = 0 := normalizationDifferential_tangent r _ hr
  have hy : dot y h = 0 := normalizationDifferential_tangent r _ hr
  have hw := reflected_unit v h hv hh
  have hxw := reflectionDifferential_tangent v h x hh hx
  have hyw := reflectionDifferential_tangent v h y hh hy
  rw [reflectionOutgoingSlope_det v q hz]
  change |slopeDet (slopeDifferential 1 1 w (reflectionDifferential v h x))
    (slopeDifferential 1 1 w (reflectionDifferential v h y))| = _
  rw [outgoingSlopeDifferential_abs_det w _ _ hw hxw hyw hz.ne',
    reflectionDifferential_area_mul v h x y hv hh hx hy hc.le]
  exact congrArg (fun u : ℝ => (4 * dot v h) * u / |w 2|^3) (slopeHalf_chart_area q)

theorem reflectionOutgoingSlope_solidAngle (view : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, ENNReal.ofReal ((slopeHalf p 2)^3) * g p =
    ∫⁻ q in regularReflectionSlopes view,
      ENNReal.ofReal (4 * dot view (slopeHalf q) * (slopeHalf q 2)^3) *
        g (reflectionOutgoingSlope view q) := by
  rw [reflectionOutgoingSlope_changeVariables view hv hvz]
  apply setLIntegral_congr_fun (regularReflectionSlopes_measurable view)
  intro q hq
  have hc : 0 < dot view (slopeHalf q) := hq.1
  let w := reflected view (slopeHalf q)
  have hwz : 0 < w 2 := hq.2
  have hh : dot (slopeHalf q) (slopeHalf q) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hchart : slopeHalf (reflectionOutgoingSlope view q) = w :=
    slopeHalf_halfSlope w (reflected_unit view _ hv hh) hwz
  have hz : 0 < slopeHalf q 2 := normalizedReal_z_pos _ (by simp)
  dsimp only
  rw [hchart, reflectionOutgoingSlope_abs_det view q hv hc hwz, abs_of_pos hwz,
    ← mul_assoc, ← ENNReal.ofReal_mul]
  · congr 2
    exact div_mul_cancel₀ _ (pow_ne_zero _ hwz.ne')
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le) (pow_nonneg hz.le _))
      (pow_nonneg hwz.le _)

end MtlxSpec.Transport
