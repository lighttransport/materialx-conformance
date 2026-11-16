import MtlxSpec.VndfCellCertificate

/-! Computable rational direction bounds from accepted cap cells.
SPEC: MaterialX.PBRSpec.md L319-350
A geometry error bound does not certify a BSDF response or albedo.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def capCellRawL1Q (ax ay : Bits) (m : Rat) : Rat :=
  (value ax+value ay)*(capCellRadialErrorQ m+52/16777216)+67/16777216

def capCellDirectionErrorQ (ax ay : Bits) (m : Rat) (j1 : Nat) : Rat :=
  1/65536+2*capCellRawL1Q ax ay m/capCellLengthQ j1

theorem sqrt_sum_squares_le_sum (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    Real.sqrt (x^2+y^2+z^2)≤x+y+z := by
  have hn : 0≤x^2+y^2+z^2 := by positivity
  have hs := Real.sq_sqrt hn
  nlinarith [Real.sqrt_nonneg (x^2+y^2+z^2),mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz]

theorem capCellRawL1Q_bounds (ax ay : Bits) (m : Rat)
    (hax : 0≤value ax) (hay : 0≤value ay) (hm : 0<m) :
    Real.sqrt (vndfCellRawErrorSquared ax ay (capCellRadialErrorQ m))≤(capCellRawL1Q ax ay m:ℝ) := by
  have hm0 : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  have he : (0:ℝ)≤(capCellRadialErrorQ m:ℝ) := by
    simp only [capCellRadialErrorQ,Rat.cast_min,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    exact le_min (by norm_num) (div_nonneg (by norm_num) hm0.le)
  have hx : (0:ℝ)≤(value ax:ℝ) := by exact_mod_cast hax
  have hy : (0:ℝ)≤(value ay:ℝ) := by exact_mod_cast hay
  have h := sqrt_sum_squares_le_sum
    ((value ax:ℝ)*((capCellRadialErrorQ m:ℝ)+52/16777216)+9/16777216)
    ((value ay:ℝ)*((capCellRadialErrorQ m:ℝ)+52/16777216)+9/16777216)
    (49/16777216) (by positivity) (by positivity) (by norm_num)
  unfold vndfCellRawErrorSquared
  convert h using 1
  push_cast [capCellRawL1Q]
  ring

theorem checkedCapCell_half_direction_rational (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some out) (hax : value ax≤1) (hay : value ay≤1)
    (j0 j1 : Nat) (Z m : Rat)
    (hc : checkCapCell (value out.z.lower) (value out.z.upper) j0 j1 Z m=true)
    (i j : Nat) (hi : i<16777216) (hj0 : j0≤j) (hj1 : j≤j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) k|≤
      (capCellDirectionErrorQ ax ay m j1:ℝ) := by
  have hs := (certifyStretchedView_sources ax ay view out hv).1
  have ha : CapCellAccepted (value out.z.lower) (value out.z.upper) j0 j1 Z m := of_decide_eq_true hc
  have hm := checkedCapCell_sampler_margins ax ay view out hv j0 j1 Z m hc i j hj0 hj1
  have he := checkedCapCell_half_direction ax ay view out hv hax hay j0 j1 Z m hc i j hi hj0 hj1 k
  have hl1 := capCellRawL1Q_bounds ax ay m hs.2.2.2.1.le hs.2.2.2.2.1.le ha.2.2.2.2.1
  have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 (by norm_num : (0:ℝ)≤2)) hm.2.2.1.le
  have hcast : (capCellDirectionErrorQ ax ay m j1:ℝ)=1/65536+2*(capCellRawL1Q ax ay m:ℝ)/(capCellLengthQ j1:ℝ) := by
    simp [capCellDirectionErrorQ]
  rw [hcast]
  exact he.trans (add_le_add_right hd _)

structure VndfDirectionCellCertificate where
  stretched : StretchedViewCertificate
  cap : CapCellCertificate
  error : Rat

def certifyVndfDirectionCell (ax ay : Bits) (view : BitVec3) (j0 j1 : Nat) :
    Option VndfDirectionCellCertificate := do
  if value ax≤1 ∧ value ay≤1 then do
    let v ← certifyStretchedView ax ay view
    let c ← certifyCapCell (value v.z.lower) (value v.z.upper) j0 j1
    some ⟨v,c,capCellDirectionErrorQ ax ay c.radialMargin j1⟩
  else none

theorem certifyVndfDirectionCell_sound (ax ay : Bits) (view : BitVec3) (j0 j1 : Nat)
    (out : VndfDirectionCellCertificate)
    (h : certifyVndfDirectionCell ax ay view j0 j1=some out)
    (i j : Nat) (hi : i<16777216) (hj0 : j0≤j) (hj1 : j≤j1) (k : Fin 3) :
    |(verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector k-
      MtlxSpec.Transport.anisotropicCapHalf (value ax) (value ay)
        ![(value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)) k|≤(out.error:ℝ) := by
  unfold certifyVndfDirectionCell at h
  split_ifs at h with ha
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact checkedCapCell_half_direction_rational ax ay view v hv ha.1 ha.2 j0 j1
    c.heightBound c.radialMargin (certifyCapCell_sound _ _ _ _ _ hc) i j hi hj0 hj1 k

end MtlxSpec.Certified
