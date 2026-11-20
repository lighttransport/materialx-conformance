import MtlxSpec.MicrofacetTransport

namespace MtlxSpec.Transport

/-- SPEC: MaterialX.PBRSpec.md L572-590, L628-647
Exact real zero-extinction branch of LightRT's conductor Fresnel, after
clamping the incident cosine. -/
noncomputable def zeroExtinctionConductorPower (n c : ℝ) : ℝ :=
  let sin2 := 1 - c^2
  let t0 := n^2 - sin2
  let ab := |t0|
  let aa := Real.sqrt (max (0.5 * (ab + t0)) 0)
  let t1 := ab + c^2
  let t2 := 2 * aa * c
  let t3 := c^2 * ab + sin2^2
  let t4 := t2 * sin2
  if t1 + t2 ≤ 0 ∨ t3 + t4 ≤ 0 then 1 else
    let rs := (t1-t2)/(t1+t2)
    let rp := rs*(t3-t4)/(t3+t4)
    (rp+rs)/2

theorem zeroExtinctionConductorPower_eq_dielectric (n c : ℝ)
    (hn : 0 < n) (hc : 0 < c) (hc1 : c ≤ 1) :
    zeroExtinctionConductorPower n c = MtlxSpec.nativeDielectricPowerFresnel (1/n) c := by
  let s := 1 - c^2
  let d := n^2 - s
  have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
  have hdisc : 1 - (1/n)^2 * (1-c^2) = d/n^2 := by
    dsimp [d, s]
    field_simp
  unfold zeroExtinctionConductorPower MtlxSpec.nativeDielectricPowerFresnel
  change (if |d| + c^2 + 2 * Real.sqrt (max (0.5 * (|d|+d)) 0) * c ≤ 0 ∨
      c^2 * |d| + s^2 + 2 * Real.sqrt (max (0.5 * (|d|+d)) 0) * c * s ≤ 0 then 1 else
      (((|d|+c^2 - 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c) /
          (|d|+c^2 + 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c) *
        (c^2*|d|+s^2 - 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c*s) /
          (c^2*|d|+s^2 + 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c*s)) +
        (|d|+c^2 - 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c) /
          (|d|+c^2 + 2*Real.sqrt (max (0.5*(|d|+d)) 0)*c))/2) = _
  rw [hdisc]
  by_cases h : d ≤ 0
  · rw [if_pos (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)), abs_of_nonpos h]
    rw [show 0.5 * (-d + d) = 0 by ring, max_self, Real.sqrt_zero]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    split_ifs with hzero
    · rfl
    · have h1 : -d + c^2 ≠ 0 := by
        have hp : 0 < c^2 := sq_pos_of_pos hc
        linarith
      have h2 : c^2 * -d + s^2 ≠ 0 := fun h2 => hzero (Or.inr h2.le)
      rw [div_self h1, one_mul, div_self h2]
      norm_num
  · have hd : 0 < d := lt_of_not_ge h
    let p := Real.sqrt d
    have hp : 0 < p := Real.sqrt_pos.mpr hd
    have hp2 : p^2 = d := Real.sq_sqrt hd.le
    have hp3 : p^2 + s = n^2 := by rw [hp2]; dsimp [d]; ring
    have hsc : s + c^2 = 1 := by dsimp [s]; ring
    rw [if_neg (not_le.mpr (div_pos hd (sq_pos_of_pos hn))), abs_of_pos hd,
      show 0.5 * (d+d) = d by ring, max_eq_left hd.le]
    have hr : Real.sqrt (d / n^2) = p/n := by
      rw [Real.sqrt_div hd.le, Real.sqrt_sq hn.le]
    rw [hr]
    change (if d+c^2+2*p*c ≤ 0 ∨ c^2*d+s^2+2*p*c*s ≤ 0 then 1 else _) = _
    have h1 : d+c^2+2*p*c = (p+c)^2 := by rw [← hp2]; ring
    have h2 : c^2*d+s^2+2*p*c*s = (c*p+s)^2 := by rw [← hp2]; ring
    have h1pos := sq_pos_of_pos (add_pos hp hc)
    have h2pos := sq_pos_of_pos (add_pos_of_pos_of_nonneg (mul_pos hc hp) hs0)
    rw [if_neg (by rw [h1,h2]; push_neg; exact ⟨h1pos,h2pos⟩), h1, h2,
      ← hp2]
    have hprod : (p-c)*(c*p-s) = n^2*c-p := by
      linear_combination c*hp3 - p*hsc
    have hsum : (p+c)*(c*p+s) = n^2*c+p := by
      linear_combination c*hp3 + p*hsc
    have hR : (p^2+c^2-2*p*c)/(p+c)^2 = MtlxSpec.interfacePower (1/n*c) (p/n) := by
      unfold MtlxSpec.interfacePower
      rw [show p^2+c^2-2*p*c = (c-p)^2 by ring]
      have hden : 0 < (1/n)*c+p/n := by positivity
      field_simp [hn.ne', (add_pos hp hc).ne', hden.ne']
      <;> ring
    have hP :
        (p^2+c^2-2*p*c)/(p+c)^2 * (c^2*p^2+s^2-2*p*c*s)/(c*p+s)^2 =
          MtlxSpec.interfacePower c (1/n*(p/n)) := by
      unfold MtlxSpec.interfacePower
      rw [show p^2+c^2-2*p*c = (p-c)^2 by ring,
        show c^2*p^2+s^2-2*p*c*s = (c*p-s)^2 by ring]
      calc
        _ = (((p-c)*(c*p-s))/((p+c)*(c*p+s)))^2 := by
          rw [div_pow, mul_pow, mul_pow]
          field_simp [(add_pos hp hc).ne', (add_pos_of_pos_of_nonneg (mul_pos hc hp) hs0).ne']
        _ = _ := by
          rw [hprod,hsum]
          have hden : 0 < n^2*c+p := by positivity
          have hden' : 0 < c+1/n*(p/n) := by positivity
          field_simp [hn.ne',hden.ne',hden'.ne']
    rw [Real.sqrt_sq hp.le, hP,hR]
    ring

private theorem interfacePower_complement_le (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    1 - MtlxSpec.interfacePower a b ≤ 4*b/a := by
  have hs := add_pos_of_pos_of_nonneg ha hb
  have hidentity : 1 - MtlxSpec.interfacePower a b = 4*a*b/(a+b)^2 := by
    unfold MtlxSpec.interfacePower
    rw [div_pow]
    field_simp [hs.ne']
    ring
  rw [hidentity]
  apply (div_le_div_iff₀ (sq_pos_of_pos hs) ha).2
  have hsq : a^2 ≤ (a+b)^2 := by nlinarith [mul_nonneg ha.le hb, sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*b by positivity)]

/-- The missing power near the critical angle is at most proportional to the
square root of the discriminant error. The inputs are physical cosines
and incident/transmitted IOR, with no denominator at the square-root boundary. -/
theorem dielectricPower_complement_near_tir (eta cosine delta : ℝ)
    (he : 0 < eta) (hc : 0 < cosine)
    (hcrit : 1-eta^2*(1-cosine^2) ≤ delta) :
    1 - MtlxSpec.nativeDielectricPowerFresnel eta cosine ≤
      2 * Real.sqrt delta * (1/(eta*cosine) + eta/cosine) := by
  let g := 1-eta^2*(1-cosine^2)
  have hden : 0 < eta*cosine := mul_pos he hc
  have hcoeff : 0 ≤ 1/(eta*cosine) + eta/cosine := by positivity
  unfold MtlxSpec.nativeDielectricPowerFresnel
  change 1 - (if g ≤ 0 then 1 else
    (MtlxSpec.interfacePower (eta*cosine) (Real.sqrt g) +
      MtlxSpec.interfacePower cosine (eta*Real.sqrt g))/2) ≤ _
  split_ifs with h
  · rw [sub_self]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcoeff
  · have hR := interfacePower_complement_le (eta*cosine) (Real.sqrt g) hden (Real.sqrt_nonneg _)
    have hP := interfacePower_complement_le cosine (eta*Real.sqrt g) hc
      (mul_nonneg he.le (Real.sqrt_nonneg _))
    calc
      _ ≤ (4 * Real.sqrt g / (eta*cosine) + 4 * (eta * Real.sqrt g) / cosine)/2 := by
        linarith only [hR, hP]
      _ = 2 * Real.sqrt g * (1/(eta*cosine) + eta/cosine) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcrit) (by norm_num)) hcoeff

end MtlxSpec.Transport
