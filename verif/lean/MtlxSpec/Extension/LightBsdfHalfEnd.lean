import MtlxSpec.Extension.LightBsdfHalfRel
import MtlxSpec.Extension.LightBsdfTurnSinCos

/-! EXT-SUPPORT: EXT-003 — `lb_half`, end to end: from the raw inputs to the output direction.

`LightBsdfHalfRel.lb_half_error` bounds the output against the ideal sampler on the binary32 view
`(p_x, p_y, v_z) = (fl(a v_x), fl(a v_y), v_z)` and takes the sine and cosine errors as hypotheses.
This module closes both gaps: the ideal sampler is moved to the exact view `(a v_x, a v_y, v_z)`
(rounding the view moves the unit vector by at most `2 u`, and `r = sqrt(1 - z²)` turns that into a
`sqrt(4 u)` shift of the radius), and the sine and cosine are the verified `turnSincos` of
`LightBsdfTurnSinCos`, which is within `2^-20 ≤ 10⁻⁶`. -/

namespace MtlxSpec.LightBsdf.HalfEnd

open MtlxSpec.LobeError MtlxSpec.LightBsdf.HalfRel

/-- A component of a vector of `ℝ³` is at most its norm. -/
theorem comp_le (x y z : ℝ) : |x| ≤ ‖(!₂[x, y, z] : V3)‖ ∧ |y| ≤ ‖(!₂[x, y, z] : V3)‖ ∧
    |z| ≤ ‖(!₂[x, y, z] : V3)‖ := by
  rw [norm3]
  exact ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg z]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg z]),
    Real.abs_le_sqrt (by nlinarith [sq_nonneg x, sq_nonneg y])⟩

/-- A vector whose components are all at most `β` has norm at most `√3 β`. -/
theorem norm3_le {x y z β : ℝ} (hx : |x| ≤ β) (hy : |y| ≤ β) (hz : |z| ≤ β) :
    ‖(!₂[x, y, z] : V3)‖ ≤ Real.sqrt 3 * β := by
  have hβ : 0 ≤ β := (abs_nonneg x).trans hx
  rw [norm3, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have sq : ∀ t : ℝ, |t| ≤ β → t ^ 2 ≤ β ^ 2 := fun t ht => by
    have := sq_abs t
    nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.2 ht) (by linarith [abs_nonneg t] : 0 ≤ β + |t|)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, h3]
  nlinarith [sq x hx, sq y hy, sq z hz]

/-- The unit vector of a view, componentwise. -/
theorem unit3 (px py vz : ℝ) :
    ‖(!₂[px, py, vz] : V3)‖⁻¹ • (!₂[px, py, vz] : V3) =
      (!₂[sx0 px py vz, sy0 px py vz, sz0 px py vz] : V3) := by
  have e : px ^ 2 + py ^ 2 + vz ^ 2 = px * px + py * py + vz * vz := by ring
  rw [norm3, smul3, e]
  unfold sx0 sy0 sz0
  congr 1
  simp [div_eq_inv_mul]

/-- The third component of the unit vector of a nonzero view is in `[-1, 1]`. -/
theorem sz0_mem {px py vz : ℝ} (hN : 0 < px * px + py * py + vz * vz) : |sz0 px py vz| ≤ 1 := by
  have hS : 0 < Real.sqrt (px * px + py * py + vz * vz) := Real.sqrt_pos.2 hN
  unfold sz0
  rw [abs_div, abs_of_pos hS, div_le_one hS]
  exact Real.abs_le_sqrt (by nlinarith [mul_self_nonneg px, mul_self_nonneg py])

/-- **Rounding the stretched view moves its unit vector by at most `2 u`** in each component. -/
theorem view_round {u a vx vy vz px py : ℝ} (hu0 : 0 ≤ u)
    (hvz : 0 < (a * vx) * (a * vx) + (a * vy) * (a * vy) + vz * vz)
    (fx : Fl u (a * vx) px) (fy : Fl u (a * vy) py) :
    |sx0 px py vz - sx0 (a * vx) (a * vy) vz| ≤ 2 * u ∧
    |sy0 px py vz - sy0 (a * vx) (a * vy) vz| ≤ 2 * u ∧
    |sz0 px py vz - sz0 (a * vx) (a * vy) vz| ≤ 2 * u := by
  set ax := a * vx with hax
  set ay := a * vy with hay
  have hv : (!₂[ax, ay, vz] : V3) ≠ 0 := by
    refine norm_pos_iff.1 ?_
    rw [norm3]; exact Real.sqrt_pos.2 (by nlinarith)
  have hvn : 0 < ‖(!₂[ax, ay, vz] : V3)‖ := norm_pos_iff.2 hv
  have sqd : ∀ p t : ℝ, |p - t| ≤ u * |t| → (p - t) ^ 2 ≤ u ^ 2 * t ^ 2 := by
    intro p t h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow, sq_abs] at this
  have d1 := sqd px ax fx.abs_sub
  have d2 := sqd py ay fy.abs_sub
  have hdiff : (!₂[px, py, vz] : V3) - (!₂[ax, ay, vz] : V3) = (!₂[px - ax, py - ay, 0] : V3) := by
    ext i; fin_cases i <;> simp
  have hw : ‖(!₂[px, py, vz] : V3) - (!₂[ax, ay, vz] : V3)‖ ≤ u * ‖(!₂[ax, ay, vz] : V3)‖ := by
    rw [hdiff, norm3, norm3, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [d1, d2, mul_nonneg (sq_nonneg u) (sq_nonneg vz)]
  have hp := NormalizeRel.normalize_perturb (!₂[ax, ay, vz] : V3) (!₂[px, py, vz] : V3) hv
  have hp2 : 2 * ‖(!₂[px, py, vz] : V3) - (!₂[ax, ay, vz] : V3)‖ / ‖(!₂[ax, ay, vz] : V3)‖ ≤ 2 * u := by
    rw [div_le_iff₀ hvn]; nlinarith
  rw [unit3, unit3] at hp
  have e : (!₂[sx0 px py vz, sy0 px py vz, sz0 px py vz] : V3) -
      (!₂[sx0 ax ay vz, sy0 ax ay vz, sz0 ax ay vz] : V3) =
      (!₂[sx0 px py vz - sx0 ax ay vz, sy0 px py vz - sy0 ax ay vz, sz0 px py vz - sz0 ax ay vz] : V3) := by
    ext i; fin_cases i <;> simp
  rw [e] at hp
  have c := comp_le (sx0 px py vz - sx0 ax ay vz) (sy0 px py vz - sy0 ax ay vz) (sz0 px py vz - sz0 ax ay vz)
  exact ⟨c.1.trans (hp.trans hp2), c.2.1.trans (hp.trans hp2), c.2.2.trans (hp.trans hp2)⟩

/-- **The ideal sampler on two views whose unit vectors differ by at most `2 u` per component:**
the half-vectors `q*` differ by at most `√3 (√(4u) + 4u)`. -/
theorem qstar_round {u a w φ px py qx qy vz : ℝ} (hu0 : 0 ≤ u) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hvz : 0 < px * px + py * py + vz * vz)
    (hvq : 0 < qx * qx + qy * qy + vz * vz)
    (hx : |sx0 px py vz - sx0 qx qy vz| ≤ 2 * u) (hy : |sy0 px py vz - sy0 qx qy vz| ≤ 2 * u)
    (hz : |sz0 px py vz - sz0 qx qy vz| ≤ 2 * u) :
    ‖qStar a w φ px py vz - qStar a w φ qx qy vz‖ ≤ Real.sqrt 3 * (Real.sqrt (4 * u) + 4 * u) := by
  have m1 := sz0_mem hvz
  have m2 := sz0_mem hvq
  have zb : ∀ sz : ℝ, |sz| ≤ 1 → |z0 w sz| ≤ 1 := fun sz h => by
    have h' := abs_le.1 h
    unfold z0; rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 1 + sz),
      mul_nonneg (sub_nonneg.2 hw1) (by linarith : (0 : ℝ) ≤ 1 - sz),
      mul_nonneg (sub_nonneg.2 hw1) (by linarith : (0 : ℝ) ≤ 1 + sz)]
  have hz1 := zb _ m1
  have hz2 := zb _ m2
  have hdz : |z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz)| ≤ 2 * u := by
    have e : z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz) = -(w * (sz0 px py vz - sz0 qx qy vz)) := by
      unfold z0; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hw0]
    nlinarith [abs_nonneg (sz0 px py vz - sz0 qx qy vz)]
  have hr : |r0 (z0 w (sz0 px py vz)) - r0 (z0 w (sz0 qx qy vz))| ≤ Real.sqrt (4 * u) := by
    unfold r0
    have h1 : 0 ≤ 1 - z0 w (sz0 px py vz) * z0 w (sz0 px py vz) := by
      have := abs_le.1 hz1; nlinarith
    have h2 : 0 ≤ 1 - z0 w (sz0 qx qy vz) * z0 w (sz0 qx qy vz) := by
      have := abs_le.1 hz2; nlinarith
    refine (abs_sqrt_sub_sqrt_le h1 h2).trans (Real.sqrt_le_sqrt ?_)
    have e : (1 - z0 w (sz0 px py vz) * z0 w (sz0 px py vz)) - (1 - z0 w (sz0 qx qy vz) * z0 w (sz0 qx qy vz)) =
        -((z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz)) * (z0 w (sz0 px py vz) + z0 w (sz0 qx qy vz))) := by ring
    rw [e, abs_neg, abs_mul]
    have hs : |z0 w (sz0 px py vz) + z0 w (sz0 qx qy vz)| ≤ 2 := by
      have := abs_add_le (z0 w (sz0 px py vz)) (z0 w (sz0 qx qy vz)); linarith
    nlinarith [abs_nonneg (z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz)),
      abs_nonneg (z0 w (sz0 px py vz) + z0 w (sz0 qx qy vz)),
      mul_le_mul hdz hs (abs_nonneg _) (by positivity)]
  have hsq : 0 ≤ Real.sqrt (4 * u) := Real.sqrt_nonneg _
  have hcomp : ∀ (t : ℝ) (s s' : ℝ), |t| ≤ 1 → |s - s'| ≤ 2 * u →
      |a * (r0 (z0 w (sz0 px py vz)) * t + s) - a * (r0 (z0 w (sz0 qx qy vz)) * t + s')| ≤
        Real.sqrt (4 * u) + 4 * u := by
    intro t s s' ht hs
    have e : a * (r0 (z0 w (sz0 px py vz)) * t + s) - a * (r0 (z0 w (sz0 qx qy vz)) * t + s') =
        a * ((r0 (z0 w (sz0 px py vz)) - r0 (z0 w (sz0 qx qy vz))) * t + (s - s')) := by ring
    rw [e, abs_mul, abs_of_nonneg ha0]
    have h1 : |(r0 (z0 w (sz0 px py vz)) - r0 (z0 w (sz0 qx qy vz))) * t + (s - s')| ≤
        Real.sqrt (4 * u) + 2 * u := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul hr ht (abs_nonneg _) hsq, abs_nonneg t,
        abs_nonneg (r0 (z0 w (sz0 px py vz)) - r0 (z0 w (sz0 qx qy vz)))]
    nlinarith [abs_nonneg ((r0 (z0 w (sz0 px py vz)) - r0 (z0 w (sz0 qx qy vz))) * t + (s - s')),
      mul_le_mul ha1 h1 (abs_nonneg _) zero_le_one]
  have cx := hcomp (Real.cos φ) _ _ (Real.abs_cos_le_one φ) hx
  have cy := hcomp (Real.sin φ) _ _ (Real.abs_sin_le_one φ) hy
  have cz : |(z0 w (sz0 px py vz) + sz0 px py vz) - (z0 w (sz0 qx qy vz) + sz0 qx qy vz)| ≤
      Real.sqrt (4 * u) + 4 * u := by
    have e : (z0 w (sz0 px py vz) + sz0 px py vz) - (z0 w (sz0 qx qy vz) + sz0 qx qy vz) =
        (z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz)) + (sz0 px py vz - sz0 qx qy vz) := by ring
    rw [e]
    have := abs_add_le (z0 w (sz0 px py vz) - z0 w (sz0 qx qy vz)) (sz0 px py vz - sz0 qx qy vz)
    linarith
  have e : qStar a w φ px py vz - qStar a w φ qx qy vz =
      (!₂[a * (r0 (z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz) -
            a * (r0 (z0 w (sz0 qx qy vz)) * Real.cos φ + sx0 qx qy vz),
          a * (r0 (z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz) -
            a * (r0 (z0 w (sz0 qx qy vz)) * Real.sin φ + sy0 qx qy vz),
          (z0 w (sz0 px py vz) + sz0 px py vz) - (z0 w (sz0 qx qy vz) + sz0 qx qy vz)] : V3) := by
    unfold qStar; ext i; fin_cases i <;> simp
  rw [e]
  exact norm3_le cx cy cz

/-- **The azimuth `2π u` as the verified model sees it.** `lb_sincos_turn` takes `k` the nearest integer
to `4u`, `x = 4u - k` (exact, `|x| ≤ 1/2`) and the quadrant `q = k mod 4`; then `sin(2π u)` and
`cos(2π u)` are those of `(π/2)(x + q)`, because `k - q` is a multiple of `4`. -/
theorem turn_trig (u0 x : ℝ) (k : ℤ) (hx : x = 4 * u0 - k) :
    Real.sin (2 * Real.pi * u0) = Real.sin (Real.pi / 2 * (x + (((k % 4).toNat : ℕ) : ℝ))) ∧
    Real.cos (2 * Real.pi * u0) = Real.cos (Real.pi / 2 * (x + (((k % 4).toNat : ℕ) : ℝ))) := by
  have hq : (((k % 4).toNat : ℕ) : ℤ) = k % 4 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hk : (k : ℝ) = (((k % 4).toNat : ℕ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) := by
    have h : k % 4 + 4 * (k / 4) = k := by omega
    have h2 : ((((k % 4).toNat : ℕ) : ℤ) : ℝ) + 4 * ((k / 4 : ℤ) : ℝ) = (k : ℝ) := by
      rw [hq]; exact_mod_cast h
    push_cast at h2 ⊢; linarith
  have e : 2 * Real.pi * u0 = Real.pi / 2 * (x + (((k % 4).toNat : ℕ) : ℝ)) + ((k / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hx]; linear_combination (Real.pi / 2) * hk
  rw [e]
  exact ⟨Real.sin_add_int_mul_two_pi _ _, Real.cos_add_int_mul_two_pi _ _⟩

set_option maxHeartbeats 8000000 in
/-- **`lb_half`, end to end.** The computed direction `(o_x, o_y, o_z)` is within
`5.1 u + 2√3 (1/500 + 2.1 u)/‖q̂‖ + 2√3 (√(4u) + 4u)/‖q*‖` of the ideal visible-normal half-vector
`q*/‖q*‖` of the **exact** stretched view `(a v_x, a v_y, v_z)`, where `q̂` is the same construction on
the rounded view; the azimuth `φ` has the sine and cosine of `(π/2)(x + q)` and `(s_p, c_p)` is the verified `turnSincos q x`
(`|x| ≤ 1/2`; see `turn_trig` for `φ = 2π u`). The `√(4u)` is the rounding of the view carried through `r = sqrt(1 - z²)`. -/
theorem lb_half_error_end {u a w vx vy vz φ sp cp : ℝ} {q : ℕ} {x : ℚ}
    {px py p1 p2 p3 q1 q2 l sxh syh szh : ℝ}
    {t1 t2 pz zh qz bz rh m1 m2 hxh hyh hzh : ℝ}
    {X Y p1' p2' p3' q1' q2' l' ox oy oz : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hvz : 0 < px * px + py * py + vz * vz)
    (hvq : 0 < (a * vx) * (a * vx) + (a * vy) * (a * vy) + vz * vz)
    (hx : |x| ≤ 1 / 2) (hs : Real.sin φ = Real.sin (Real.pi / 2 * ((x : ℝ) + (q : ℝ))))
    (hc : Real.cos φ = Real.cos (Real.pi / 2 * ((x : ℝ) + (q : ℝ))))
    (hsp : sp = ((MtlxSpec.Binary32.value (LightBsdf.Turn.turnSincos q x).sinBits : ℚ) : ℝ))
    (hcp : cp = ((MtlxSpec.Binary32.value (LightBsdf.Turn.turnSincos q x).cosBits : ℚ) : ℝ))
    (fpx : Fl u (a * vx) px) (fpy : Fl u (a * vy) py)
    (len0 : NormalizeRel.LengthSteps u px py vz p1 p2 p3 q1 q2 l)
    (dsx : Fl u (px / l) sxh) (dsy : Fl u (py / l) syh) (dsz : Fl u (vz / l) szh)
    (fz1 : Fl u (1 - w) t1) (fz2 : Fl u (1 + szh) t2) (fz3 : Fl u (t1 * t2) pz)
    (fz4 : Fl u (pz - szh) zh)
    (fr1 : Fl u (zh * zh) qz) (fr2 : Fl u (1 - qz) bz) (fr3 : Fl u (Real.sqrt (max 0 bz)) rh)
    (fh1 : Fl u (rh * cp) m1) (fh2 : Fl u (m1 + sxh) hxh)
    (fh3 : Fl u (rh * sp) m2) (fh4 : Fl u (m2 + syh) hyh) (fh5 : Fl u (zh + szh) hzh)
    (fX : Fl u (a * hxh) X) (fY : Fl u (a * hyh) Y)
    (len1 : NormalizeRel.LengthSteps u X Y (max hzh 0) p1' p2' p3' q1' q2' l')
    (dX : Fl u (X / l') ox) (dY : Fl u (Y / l') oy) (dZ : Fl u (max hzh 0 / l') oz)
    (hN : 0 < X * X + Y * Y + max hzh 0 * max hzh 0)
    (hq : 0 < ‖qStar a w φ px py vz‖) (hq2 : 0 < ‖qStar a w φ (a * vx) (a * vy) vz‖) :
    ‖(!₂[ox, oy, oz] : V3) - ‖qStar a w φ (a * vx) (a * vy) vz‖⁻¹ • qStar a w φ (a * vx) (a * vy) vz‖ ≤
      (51 / 10 * u + 2 * (Real.sqrt 3 * (1 / 500 + 21 / 10 * u)) / ‖qStar a w φ px py vz‖) +
        2 * (Real.sqrt 3 * (Real.sqrt (4 * u) + 4 * u)) / ‖qStar a w φ (a * vx) (a * vy) vz‖ := by
  obtain ⟨e1, e2⟩ := LightBsdf.Turn.turnSincos_error q x hx
  have h20 : ((2 : ℝ) ^ (-20 : Int)) ≤ 1 / 1000000 := by
    rw [zpow_neg]; norm_num
  have hsp' : |sp - Real.sin φ| ≤ 1 / 1000000 := by
    rw [hsp, hs]; exact e1.trans h20
  have hcp' : |cp - Real.cos φ| ≤ 1 / 1000000 := by
    rw [hcp, hc]; exact e2.trans h20
  have h1 := lb_half_error hu0 hu ha0 ha1 hw0 hw1 hvz hsp' hcp' len0 dsx dsy dsz fz1 fz2 fz3 fz4
    fr1 fr2 fr3 fh1 fh2 fh3 fh4 fh5 fX fY len1 dX dY dZ hN hq
  obtain ⟨vx1, vy1, vz1⟩ := view_round (vx := vx) (vy := vy) hu0 hvq fpx fpy
  have hQ := qstar_round (φ := φ) hu0 ha0 ha1 hw0 hw1 hvz hvq vx1 vy1 vz1
  have hv2 : qStar a w φ (a * vx) (a * vy) vz ≠ 0 := norm_pos_iff.1 hq2
  have hp := NormalizeRel.normalize_perturb (qStar a w φ (a * vx) (a * vy) vz)
    (qStar a w φ px py vz) hv2
  have hp2 : 2 * ‖qStar a w φ px py vz - qStar a w φ (a * vx) (a * vy) vz‖ /
      ‖qStar a w φ (a * vx) (a * vy) vz‖ ≤
      2 * (Real.sqrt 3 * (Real.sqrt (4 * u) + 4 * u)) / ‖qStar a w φ (a * vx) (a * vy) vz‖ := by
    apply div_le_div_of_nonneg_right _ hq2.le; linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (!₂[ox, oy, oz] : V3)
    (‖qStar a w φ px py vz‖⁻¹ • qStar a w φ px py vz)
    (‖qStar a w φ (a * vx) (a * vy) vz‖⁻¹ • qStar a w φ (a * vx) (a * vy) vz)
  linarith

end MtlxSpec.LightBsdf.HalfEnd
