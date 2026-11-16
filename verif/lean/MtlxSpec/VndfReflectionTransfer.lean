import MtlxSpec.VndfDirectionCell2D

/-! Direction-to-reflection and horizon transfer.
SPEC: MaterialX.PBRSpec.md L319-350
The first bound is real reflection of decoded inputs. A separate roundoff
premise is required before it applies to a rounded outgoing instruction chain.
-/
namespace MtlxSpec.Certified
open Real MtlxSpec.Transport Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem dot_component_abs_bound (v w : Vec) (B C : ℝ)
    (hv : ∀ k, |v k| ≤ B) (hw : ∀ k, |w k| ≤ C) (hB : 0 ≤ B) :
    |dot v w| ≤ 3*B*C := by
  have hp (k : Fin 3) : |v k*w k| ≤ B*C := by
    rw [abs_mul]
    exact mul_le_mul (hv k) (hw k) (abs_nonneg _) hB
  have hh := (abs_add_le (v 0*w 0+v 1*w 1) (v 2*w 2)).trans
    (add_le_add (abs_add_le (v 0*w 0) (v 1*w 1)) le_rfl)
  unfold dot
  linarith [hp 0,hp 1,hp 2]

theorem reflected_half_error (v h actual : Vec) (e : ℝ)
    (hv : ∀ k, |v k| ≤ 1) (hh : ∀ k, |h k| ≤ 1)
    (he : ∀ k, |actual k-h k| ≤ e) (he1 : e ≤ 1) (k : Fin 3) :
    |reflected v actual k-reflected v h k| ≤ 18*e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he 0)
  have ha (j : Fin 3) : |actual j| ≤ 2 := by
    have ht := abs_sub_le (actual j) (h j) 0
    simp only [sub_zero] at ht
    linarith [he j,hh j]
  have hd : |dot v actual-dot v h| ≤ 3*e := by
    have ht := dot_component_abs_bound v (actual-h) 1 e hv (by simpa using he) (by norm_num)
    have hid : dot v actual-dot v h=dot v (actual-h) := by unfold dot;simp;ring
    simpa only [hid,mul_one] using ht
  have dh := dot_component_abs_bound v h 1 1 hv hh (by norm_num)
  have hid : reflected v actual k-reflected v h k=
      2*((dot v actual-dot v h)*actual k+dot v h*(actual k-h k)) := by unfold reflected;ring
  rw [hid,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hp1 : |(dot v actual-dot v h)*actual k| ≤ (3*e)*2 := by
    rw [abs_mul]
    exact mul_le_mul hd (ha k) (abs_nonneg _) (by positivity)
  have hp2 : |dot v h*(actual k-h k)| ≤ 3*e := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using dh) (he k) (abs_nonneg _) (by norm_num)
  have hs := abs_add_le ((dot v actual-dot v h)*actual k) (dot v h*(actual k-h k))
  linarith

theorem reflected_rounded_error (v h actual rounded : Vec) (e rho : ℝ)
    (hv : ∀ k, |v k| ≤ 1) (hh : ∀ k, |h k| ≤ 1)
    (he : ∀ k, |actual k-h k| ≤ e) (he1 : e ≤ 1)
    (hr : ∀ k, |rounded k-reflected v actual k| ≤ rho) (k : Fin 3) :
    |rounded k-reflected v h k| ≤ rho+18*e :=
  (abs_sub_le _ _ _).trans (add_le_add (hr k) (reflected_half_error v h actual e hv hh he he1 k))

theorem reflected_horizon_positive (idealZ actualZ E : ℝ)
    (he : |actualZ-idealZ| ≤ E) (hz : E < idealZ) : 0 < actualZ := by
  linarith [(abs_le.mp he).1]

theorem reflected_horizon_nonpositive (idealZ actualZ E : ℝ)
    (he : |actualZ-idealZ| ≤ E) (hz : idealZ+E ≤ 0) : actualZ ≤ 0 := by
  linarith [(abs_le.mp he).2]

theorem certifiedCell2D_reflection_error (ax ay : Binary32.Bits) (view : BitVec3)
    (i0 i1 j0 j1 : Nat) (out : DirectionCell2DCertificate)
    (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some out)
    (hv : ∀ k, |view.realVector k| ≤ 1) (he1 : (out.error:ℝ) ≤ 1)
    (i j : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1) (hj0 : j0 ≤ j) (hj1 : j ≤ j1) (k : Fin 3) :
    let ideal := anisotropicCapHalf (Binary32.value ax) (Binary32.value ay) view.realVector
      (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j))
    let actual := (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector
    |reflected view.realVector actual k-reflected view.realVector ideal k| ≤ 18*(out.error:ℝ) := by
  have he := fun k => certifyDirectionCell2D_sound ax ay view i0 i1 j0 j1 out hc i j hi0 hi1 hj0 hj1 k
  have hs := hc
  unfold certifyDirectionCell2D at hs
  split_ifs at hs with ha
  obtain ⟨v,hvc,hs⟩ := bindSome_exists _ _ _ hs
  obtain ⟨c,hcap,hs⟩ := bindSome_exists _ _ _ hs
  have hvzq := (certifyStretchedView_sources ax ay view v hvc).1.2.2.2.2.2
  have hvz : 0<view.realVector 2 := by
    change 0<(Binary32.value view.z:ℝ)
    exact_mod_cast hvzq
  have hj : j<16777216 := by
    have hh := certifyCapCell_sound _ _ _ _ _ hcap
    have hh' : CapCellAccepted (Binary32.value v.z.lower) (Binary32.value v.z.upper) j0 j1
      c.heightBound c.radialMargin := of_decide_eq_true hh
    have hb := hh'.2.2.2.1
    omega
  have hu := uniform24Bits_range j
  have hunit := (anisotropicCapHalf_visible (Binary32.value ax) (Binary32.value ay) view.realVector hvz
    (Binary32.value (uniform24Bits i)) (Binary32.value (uniform24Bits j))
    (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)).1
  apply reflected_half_error _ _ _ _ hv (unitVector_component_bound _ hunit)
  · intro a
    simpa [BitVec3.realVector] using he a
  · exact he1

end MtlxSpec.Certified
