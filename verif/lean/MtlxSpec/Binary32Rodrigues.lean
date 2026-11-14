import MtlxSpec.Binary32Rounding

/-!
# Binary32 Rodrigues rotation (3D unified noise)

SPEC: IEEE 754 binary32; MaterialX.StandardNodes.md (unifiednoise3d).
`unifiedRotate3dBinary32` evaluates Rodrigues' formula in binary32 in this order, with `(ax, ay, az)`
the computed axis, `c`/`s` the computed cosine and sine:

    dot    = (ax x + ay y) + az z
    cross  = ay z - az y  (and cyclic)
    factor = dot * (1 - c)
    out    = (x c + cross s) + ax factor

`rod3_binary32_pipeline_error` bounds every coordinate against the exact formula for the exact axis
with the same `c`, `s`; combined with `rod3_error` (which accounts for the angle and the cosine/sine
errors) it bounds the whole 3D pipeline for every jitter.
-/
namespace MtlxSpec
open Real

theorem fl_mul_err (a b a' b' ea eb Ba Bb : ℝ) (hA : |a' - a| ≤ ea) (hB : |b' - b| ≤ eb)
    (ha : |a| ≤ Ba) (hb : |b| ≤ Bb) :
    |fl32 (a' * b') - a * b| ≤ (Ba + ea) * eb + Bb * ea + u32 * ((Ba + ea) * (Bb + eb)) := by
  have hu := u32_pos
  have h1 := fl32_error (a' * b')
  have ha' : |a'| ≤ Ba + ea := by
    have := abs_sub_abs_le_abs_sub a' a; linarith
  have hb' : |b'| ≤ Bb + eb := by
    have := abs_sub_abs_le_abs_sub b' b; linarith
  have hab : |a' * b'| ≤ (Ba + ea) * (Bb + eb) := by
    rw [abs_mul]; exact mul_le_mul ha' hb' (abs_nonneg _) (by linarith [abs_nonneg a', abs_nonneg a])
  have hsplit : a' * b' - a * b = a' * (b' - b) + b * (a' - a) := by ring
  have h2 : |a' * b' - a * b| ≤ (Ba + ea) * eb + Bb * ea := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 : |a'| * |b' - b| ≤ (Ba + ea) * eb :=
      mul_le_mul ha' hB (abs_nonneg _) (by linarith [abs_nonneg a', abs_nonneg a])
    have e2 : |b| * |a' - a| ≤ Bb * ea := mul_le_mul hb hA (abs_nonneg _) ((abs_nonneg b).trans hb)
    linarith
  calc |fl32 (a' * b') - a * b| = |(fl32 (a' * b') - a' * b') + (a' * b' - a * b)| := by ring_nf
    _ ≤ |fl32 (a' * b') - a' * b'| + |a' * b' - a * b| := abs_add_le _ _
    _ ≤ u32 * |a' * b'| + ((Ba + ea) * eb + Bb * ea) := add_le_add h1 h2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hab hu.le]

theorem fl_add_err (a b a' b' ea eb Ba Bb : ℝ) (hA : |a' - a| ≤ ea) (hB : |b' - b| ≤ eb)
    (ha : |a| ≤ Ba) (hb : |b| ≤ Bb) :
    |fl32 (a' + b') - (a + b)| ≤ ea + eb + u32 * ((Ba + Bb) + (ea + eb)) := by
  have hu := u32_pos
  have h1 := fl32_error (a' + b')
  have hab : |a' + b'| ≤ (Ba + Bb) + (ea + eb) := by
    have e1 : |a'| ≤ Ba + ea := by have := abs_sub_abs_le_abs_sub a' a; linarith
    have e2 : |b'| ≤ Bb + eb := by have := abs_sub_abs_le_abs_sub b' b; linarith
    exact (abs_add_le _ _).trans (by linarith)
  have h2 : |(a' + b') - (a + b)| ≤ ea + eb := by
    have : (a' + b') - (a + b) = (a' - a) + (b' - b) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  calc |fl32 (a' + b') - (a + b)| = |(fl32 (a' + b') - (a' + b')) + ((a' + b') - (a + b))| := by ring_nf
    _ ≤ |fl32 (a' + b') - (a' + b')| + |(a' + b') - (a + b)| := abs_add_le _ _
    _ ≤ u32 * |a' + b'| + (ea + eb) := add_le_add h1 h2
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hab hu.le]

theorem fl_sub_err (a b a' b' ea eb Ba Bb : ℝ) (hA : |a' - a| ≤ ea) (hB : |b' - b| ≤ eb)
    (ha : |a| ≤ Ba) (hb : |b| ≤ Bb) :
    |fl32 (a' - b') - (a - b)| ≤ ea + eb + u32 * ((Ba + Bb) + (ea + eb)) := by
  have := fl_add_err a (-b) a' (-b') ea eb Ba Bb hA (by simpa [abs_sub_comm, sub_eq_add_neg] using
    (by rw [show -b' - -b = -(b' - b) by ring, abs_neg]; exact hB : |-b' - -b| ≤ eb)) ha (by simpa using hb)
  simpa [sub_eq_add_neg] using this

/-- Product of a computed axis component (error `ηa`, magnitude at most one) with an exact value. -/
theorem fl_mul_axis (a a' b ηa : ℝ) (ha : |a| ≤ 1) (hA : |a' - a| ≤ ηa) (hη0 : 0 ≤ ηa)
    (hη : ηa ≤ 1 / 1000) :
    |fl32 (a' * b) - a * b| ≤ |b| * (ηa + 2 * u32) := by
  have hu := u32_pos
  have h := fl_mul_err a b a' b ηa 0 1 |b| hA (by simp) ha le_rfl
  refine h.trans ?_
  have hb := abs_nonneg b
  nlinarith [mul_nonneg hb hu.le, mul_nonneg hb hη0, mul_nonneg (mul_nonneg hb hu.le) hη0]

theorem alg_dot (X Y Z u η : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hu1 : u ≤ 1 / 1000) (hη1 : η ≤ 1 / 1000) :
    (X * (η + 2 * u) + Y * (η + 2 * u) + u * ((X + Y) + (X * (η + 2 * u) + Y * (η + 2 * u)))) +
      Z * (η + 2 * u) +
      u * ((X + Y + Z) + ((X * (η + 2 * u) + Y * (η + 2 * u) +
        u * ((X + Y) + (X * (η + 2 * u) + Y * (η + 2 * u)))) + Z * (η + 2 * u))) ≤
    (X + Y + Z) * (η + 6 * u) := by
  have hS : 0 ≤ X + Y + Z := by linarith
  have hk : η + 2 * u ≤ 1 / 100 := by linarith
  have hXY : 0 ≤ X + Y := by linarith
  nlinarith [mul_nonneg hS hu, mul_nonneg hS hη, mul_nonneg (mul_nonneg hS hu) hu,
    mul_nonneg (mul_nonneg hS hu) hη, mul_nonneg (mul_nonneg hS hη) hη,
    mul_nonneg hZ hu, mul_nonneg (mul_nonneg hZ hu) hu, mul_nonneg (mul_nonneg hZ hu) hη,
    mul_nonneg hXY hu, mul_nonneg (mul_nonneg hXY hu) hu, mul_nonneg (mul_nonneg hXY hu) hη,
    mul_nonneg (mul_nonneg hXY hη) hη, mul_nonneg (mul_nonneg hZ hη) hη]

theorem dot_err (ax ay az axf ayf azf x y z ηa : ℝ) (hax : |ax| ≤ 1) (hay : |ay| ≤ 1)
    (haz : |az| ≤ 1) (h1 : |axf - ax| ≤ ηa) (h2 : |ayf - ay| ≤ ηa) (h3 : |azf - az| ≤ ηa)
    (hη0 : 0 ≤ ηa) (hη : ηa ≤ 1 / 1000) :
    |fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z)) - (ax * x + ay * y + az * z)| ≤
      (|x| + |y| + |z|) * (ηa + 6 * u32) := by
  have hu := u32_pos
  have hu1 := u32_le
  have px := fl_mul_axis ax axf x ηa hax h1 hη0 hη
  have py := fl_mul_axis ay ayf y ηa hay h2 hη0 hη
  have pz := fl_mul_axis az azf z ηa haz h3 hη0 hη
  have bx : |ax * x| ≤ |x| := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg ax]
  have by' : |ay * y| ≤ |y| := by rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg ay]
  have bz : |az * z| ≤ |z| := by rw [abs_mul]; nlinarith [abs_nonneg z, abs_nonneg az]
  have s1 := fl_add_err (ax * x) (ay * y) (fl32 (axf * x)) (fl32 (ayf * y)) _ _ _ _ px py bx by'
  have bxy : |ax * x + ay * y| ≤ |x| + |y| := (abs_add_le _ _).trans (by linarith)
  have s2 := fl_add_err (ax * x + ay * y) (az * z) _ (fl32 (azf * z)) _ _ _ _ s1 pz bxy bz
  refine s2.trans ?_
  have := alg_dot |x| |y| |z| u32 ηa (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hu.le hη0 hu1 hη
  have e : (|x| + |y|) = |x| + |y| := rfl
  nlinarith [this]

theorem cross_err (aj ak aj' ak' q1 q2 ηa : ℝ) (haj : |aj| ≤ 1) (hak : |ak| ≤ 1)
    (h1 : |aj' - aj| ≤ ηa) (h2 : |ak' - ak| ≤ ηa) (hη0 : 0 ≤ ηa) (hη : ηa ≤ 1 / 1000) :
    |fl32 (fl32 (aj' * q1) - fl32 (ak' * q2)) - (aj * q1 - ak * q2)| ≤
      (|q1| + |q2|) * (ηa + 4 * u32) := by
  have hu := u32_pos
  have hu1 := u32_le
  have p1 := fl_mul_axis aj aj' q1 ηa haj h1 hη0 hη
  have p2 := fl_mul_axis ak ak' q2 ηa hak h2 hη0 hη
  have b1 : |aj * q1| ≤ |q1| := by rw [abs_mul]; nlinarith [abs_nonneg q1, abs_nonneg aj]
  have b2 : |ak * q2| ≤ |q2| := by rw [abs_mul]; nlinarith [abs_nonneg q2, abs_nonneg ak]
  have s := fl_sub_err (aj * q1) (ak * q2) _ _ _ _ _ _ p1 p2 b1 b2
  refine s.trans ?_
  have h1' := abs_nonneg q1
  have h2' := abs_nonneg q2
  nlinarith [mul_nonneg h1' hu.le, mul_nonneg h2' hu.le, mul_nonneg h1' hη0, mul_nonneg h2' hη0,
    mul_nonneg (mul_nonneg h1' hu.le) hu.le, mul_nonneg (mul_nonneg h2' hu.le) hu.le,
    mul_nonneg (mul_nonneg h1' hu.le) hη0, mul_nonneg (mul_nonneg h2' hu.le) hη0]

theorem factor_err (d d' c M ηd : ℝ) (hd : |d| ≤ M) (hd' : |d' - d| ≤ M * ηd) (hc : |c| ≤ 2)
    (hM : 0 ≤ M) (hηd0 : 0 ≤ ηd) (hηd : ηd ≤ 1 / 100) :
    |fl32 (d' * fl32 (1 - c)) - d * (1 - c)| ≤ M * (3 * ηd + 26 * u32) := by
  have hu := u32_pos
  have hu1 := u32_le
  have h1c : |1 - c| ≤ 3 := by
    have := abs_sub (1 : ℝ) c; simp at this; linarith
  have he : |fl32 (1 - c) - (1 - c)| ≤ 3 * u32 := by
    have := fl32_error (1 - c); nlinarith [abs_nonneg (1 - c)]
  have h := fl_mul_err d (1 - c) d' (fl32 (1 - c)) (M * ηd) (3 * u32) M 3 hd' he hd h1c
  refine h.trans ?_
  nlinarith [mul_nonneg hM hu.le, mul_nonneg hM hηd0, mul_nonneg (mul_nonneg hM hu.le) hu.le,
    mul_nonneg (mul_nonneg hM hu.le) hηd0, mul_nonneg (mul_nonneg hM hηd0) hηd0]

theorem alg_e2 (Q M u η : ℝ) (hQ : 0 ≤ Q) (hQM : Q ≤ M) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hu1 : u ≤ 1 / 1000) (hη1 : η ≤ 1 / 1000) :
    (Q + Q * (η + 4 * u)) * 0 + 2 * (Q * (η + 4 * u)) + u * ((Q + Q * (η + 4 * u)) * (2 + 0)) ≤
      M * (2 * η + 11 * u) := by
  have hk : η + 4 * u ≤ 1 / 100 := by linarith
  have h1 : Q * (η + 4 * u) ≤ M * (η + 4 * u) :=
    mul_le_mul_of_nonneg_right hQM (by linarith)
  have h2 : u * (Q * (η + 4 * u)) ≤ u * (Q * (1 / 100)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hQ) hu
  have h3 : u * Q ≤ u * M := mul_le_mul_of_nonneg_left hQM hu
  have hM : 0 ≤ M := hQ.trans hQM
  nlinarith [mul_nonneg hu hM]

theorem alg_e3 (M u η ηd : ℝ) (hM : 0 ≤ M) (hu : 0 ≤ u) (hη : 0 ≤ η) (hηd : 0 ≤ ηd)
    (hu1 : u ≤ 1 / 1000) (hη1 : η ≤ 1 / 1000) (hηd1 : ηd ≤ 1 / 100) :
    (1 + η) * (M * (3 * ηd + 26 * u)) + 3 * M * η +
      u * ((1 + η) * (3 * M + M * (3 * ηd + 26 * u))) ≤ M * (4 * η + 4 * ηd + 30 * u) := by
  nlinarith [mul_nonneg hM hu, mul_nonneg hM hη, mul_nonneg hM hηd, mul_nonneg (mul_nonneg hM hu) hu,
    mul_nonneg (mul_nonneg hM hu) hη, mul_nonneg (mul_nonneg hM hη) hη,
    mul_nonneg (mul_nonneg hM hη) hηd, mul_nonneg (mul_nonneg hM hu) hηd]

theorem alg_coord (P Q M u η ηd e1 e2 e3 : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : P + Q ≤ M)
    (hu : 0 ≤ u) (hη : 0 ≤ η) (hηd : 0 ≤ ηd) (hu1 : u ≤ 1 / 1000) (hη1 : η ≤ 1 / 1000)
    (hηd1 : ηd ≤ 1 / 100) (he1 : e1 ≤ 2 * u * M) (he2 : e2 ≤ M * (2 * η + 11 * u))
    (he3 : e3 ≤ M * (4 * η + 4 * ηd + 30 * u)) (h1n : 0 ≤ e1) (h2n : 0 ≤ e2) (h3n : 0 ≤ e3) :
    (e1 + e2 + u * ((2 * P + 2 * Q) + (e1 + e2))) + e3 +
        u * ((2 * P + 2 * Q + 3 * M) + ((e1 + e2 + u * ((2 * P + 2 * Q) + (e1 + e2))) + e3)) ≤
      M * (7 * η + 5 * ηd + 60 * u) := by
  have hM : 0 ≤ M := by linarith
  have hk1 : e1 ≤ M / 500 := by nlinarith [mul_nonneg hM hu]
  have hk2 : e2 ≤ M / 50 := by nlinarith [mul_nonneg hM hu, mul_nonneg hM hη]
  have hk3 : e3 ≤ M / 5 := by nlinarith [mul_nonneg hM hu, mul_nonneg hM hη, mul_nonneg hM hηd]
  nlinarith [mul_nonneg hM hu, mul_nonneg hM hη, mul_nonneg hM hηd, mul_nonneg (mul_nonneg hM hu) hu,
    mul_nonneg (mul_nonneg hM hu) hη, mul_nonneg hu h1n, mul_nonneg hu h2n, mul_nonneg hu h3n,
    mul_le_mul_of_nonneg_left hk1 hu, mul_le_mul_of_nonneg_left hk2 hu,
    mul_le_mul_of_nonneg_left hk3 hu, mul_le_mul_of_nonneg_left (hPQ) hu]

/-- One coordinate of the binary32 Rodrigues evaluation: `(p c + cross s) + a_i factor` with `cross`
and `factor` computed as in the pipeline, against the exact formula for the exact axis and the same
`c`, `s`. `M ≥ |p| + |q₁| + |q₂|` and the computed dot product is within `M ηd` of the exact one. -/
theorem coord_err (p q1 q2 ai aj ak ai' aj' ak' c s d d' ηa ηd M : ℝ)
    (hai : |ai| ≤ 1) (haj : |aj| ≤ 1) (hak : |ak| ≤ 1)
    (h1 : |ai' - ai| ≤ ηa) (h2 : |aj' - aj| ≤ ηa) (h3 : |ak' - ak| ≤ ηa)
    (hη0 : 0 ≤ ηa) (hη : ηa ≤ 1 / 1000) (hc : |c| ≤ 2) (hs : |s| ≤ 2)
    (hM : |p| + |q1| + |q2| ≤ M) (hd : |d| ≤ M) (hd' : |d' - d| ≤ M * ηd)
    (hηd0 : 0 ≤ ηd) (hηd : ηd ≤ 1 / 100) :
    |fl32 (fl32 (fl32 (p * c) + fl32 (fl32 (fl32 (aj' * q1) - fl32 (ak' * q2)) * s)) +
        fl32 (ai' * fl32 (d' * fl32 (1 - c)))) -
      (p * c + (aj * q1 - ak * q2) * s + ai * (d * (1 - c)))| ≤
      M * (7 * ηa + 5 * ηd + 60 * u32) := by
  have hu := u32_pos
  have hu1 := u32_le
  have hp := abs_nonneg p
  have hq1 := abs_nonneg q1
  have hq2 := abs_nonneg q2
  have hM0 : 0 ≤ M := by linarith
  have hQ0 : 0 ≤ |q1| + |q2| := by linarith
  have cr := cross_err aj ak aj' ak' q1 q2 ηa haj hak h2 h3 hη0 hη
  have crB : |aj * q1 - ak * q2| ≤ |q1| + |q2| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg aj, abs_nonneg ak, abs_nonneg q1, abs_nonneg q2]
  have fa := factor_err d d' c M ηd hd hd' hc hM0 hηd0 hηd
  have h1c : |d * (1 - c)| ≤ 3 * M := by
    have : |1 - c| ≤ 3 := by have := abs_sub (1 : ℝ) c; simp at this; linarith
    rw [abs_mul]; nlinarith [abs_nonneg d]
  have t1 := fl_mul_err p c p c 0 0 |p| 2 (by simp) (by simp) le_rfl hc
  have t1b : |p * c| ≤ 2 * |p| := by rw [abs_mul]; nlinarith [abs_nonneg c]
  have t2 := fl_mul_err (aj * q1 - ak * q2) s _ s ((|q1| + |q2|) * (ηa + 4 * u32)) 0 (|q1| + |q2|) 2
    cr (by simp) crB hs
  have t2b : |(aj * q1 - ak * q2) * s| ≤ 2 * (|q1| + |q2|) := by
    rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (aj * q1 - ak * q2)]
  have t3 := fl_mul_err ai (d * (1 - c)) ai' _ ηa (M * (3 * ηd + 26 * u32)) 1 (3 * M) h1 fa hai h1c
  have s1 := fl_add_err (p * c) ((aj * q1 - ak * q2) * s) _ _ _ _ _ _ t1 t2 t1b t2b
  have b12 : |p * c + (aj * q1 - ak * q2) * s| ≤ 2 * |p| + 2 * (|q1| + |q2|) :=
    (abs_add_le _ _).trans (by linarith)
  have b3 : |ai * (d * (1 - c))| ≤ 3 * M := by
    rw [abs_mul]; nlinarith [abs_nonneg ai, abs_nonneg (d * (1 - c))]
  have s2 := fl_add_err (p * c + (aj * q1 - ak * q2) * s) (ai * (d * (1 - c))) _ _ _ _ _ _ s1 t3 b12 b3
  refine s2.trans ?_
  have e1n : 0 ≤ (|p| + 0) * 0 + 2 * 0 + u32 * ((|p| + 0) * (2 + 0)) := by positivity
  have e1M : (|p| + 0) * 0 + 2 * 0 + u32 * ((|p| + 0) * (2 + 0)) ≤ 2 * u32 * M := by
    have e : (|p| + 0) * 0 + 2 * 0 + u32 * ((|p| + 0) * (2 + 0)) = 2 * (u32 * |p|) := by ring
    have := mul_le_mul_of_nonneg_left (show |p| ≤ M by linarith) hu.le
    rw [e]; linarith
  have e2M := alg_e2 (|q1| + |q2|) M u32 ηa hQ0 (by linarith) hu.le hη0 hu1 hη
  have e2n : 0 ≤ ((|q1| + |q2|) + (|q1| + |q2|) * (ηa + 4 * u32)) * 0 +
      2 * ((|q1| + |q2|) * (ηa + 4 * u32)) +
      u32 * (((|q1| + |q2|) + (|q1| + |q2|) * (ηa + 4 * u32)) * (2 + 0)) := by positivity
  have e3M := alg_e3 M u32 ηa ηd hM0 hu.le hη0 hηd0 hu1 hη hηd
  have e3n : 0 ≤ (1 + ηa) * (M * (3 * ηd + 26 * u32)) + 3 * M * ηa +
      u32 * ((1 + ηa) * (3 * M + M * (3 * ηd + 26 * u32))) := by positivity
  exact alg_coord |p| (|q1| + |q2|) M u32 ηa ηd _ _ _ hp hQ0 (by linarith) hu.le hη0 hηd0 hu1 hη hηd
    e1M e2M e3M e1n e2n e3n

/-- The binary32 Rodrigues pipeline of `unifiedRotate3dBinary32` against the exact formula for the
exact axis with the same `c`, `s`: every coordinate is within `M (12 ηa + 90 u)` for
`M = |x| + |y| + |z|`, when the computed axis is within `ηa` of the exact one. -/
theorem rod3_binary32_pipeline_error (x y z ax ay az axf ayf azf c s ηa : ℝ)
    (hax : |ax| ≤ 1) (hay : |ay| ≤ 1) (haz : |az| ≤ 1)
    (h1 : |axf - ax| ≤ ηa) (h2 : |ayf - ay| ≤ ηa) (h3 : |azf - az| ≤ ηa)
    (hη0 : 0 ≤ ηa) (hη : ηa ≤ 1 / 1000) (hc : |c| ≤ 2) (hs : |s| ≤ 2) :
    let d' := fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z))
    let fac := fl32 (d' * fl32 (1 - c))
    |fl32 (fl32 (fl32 (x * c) + fl32 (fl32 (fl32 (ayf * z) - fl32 (azf * y)) * s)) + fl32 (axf * fac)) -
        (x * c + (ay * z - az * y) * s + ax * (ax * x + ay * y + az * z) * (1 - c))| ≤
        (|x| + |y| + |z|) * (12 * ηa + 90 * u32) ∧
    |fl32 (fl32 (fl32 (y * c) + fl32 (fl32 (fl32 (azf * x) - fl32 (axf * z)) * s)) + fl32 (ayf * fac)) -
        (y * c + (az * x - ax * z) * s + ay * (ax * x + ay * y + az * z) * (1 - c))| ≤
        (|x| + |y| + |z|) * (12 * ηa + 90 * u32) ∧
    |fl32 (fl32 (fl32 (z * c) + fl32 (fl32 (fl32 (axf * y) - fl32 (ayf * x)) * s)) + fl32 (azf * fac)) -
        (z * c + (ax * y - ay * x) * s + az * (ax * x + ay * y + az * z) * (1 - c))| ≤
        (|x| + |y| + |z|) * (12 * ηa + 90 * u32) := by
  intro d' fac
  have hu := u32_pos
  have hu1 := u32_le
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  have hd := dot_err ax ay az axf ayf azf x y z ηa hax hay haz h1 h2 h3 hη0 hη
  have hdb : |ax * x + ay * y + az * z| ≤ |x| + |y| + |z| := by
    have e1 : |ax * x| ≤ |x| := by rw [abs_mul]; nlinarith [abs_nonneg ax]
    have e2 : |ay * y| ≤ |y| := by rw [abs_mul]; nlinarith [abs_nonneg ay]
    have e3 : |az * z| ≤ |z| := by rw [abs_mul]; nlinarith [abs_nonneg az]
    have := abs_add_le (ax * x + ay * y) (az * z)
    have := abs_add_le (ax * x) (ay * y)
    linarith
  have hηd : 0 ≤ ηa + 6 * u32 := by positivity
  have hηd1 : ηa + 6 * u32 ≤ 1 / 100 := by linarith
  have hd2 : |d' - (ax * x + ay * y + az * z)| ≤ (|x| + |y| + |z|) * (ηa + 6 * u32) := hd
  refine ⟨?_, ?_, ?_⟩
  · have := coord_err x z y ax ay az axf ayf azf c s (ax * x + ay * y + az * z) d' ηa (ηa + 6 * u32)
      (|x| + |y| + |z|) hax hay haz h1 h2 h3 hη0 hη hc hs (by linarith) hdb hd2 hηd hηd1
    have e : ax * (ax * x + ay * y + az * z) * (1 - c) = ax * ((ax * x + ay * y + az * z) * (1 - c)) := by ring
    rw [e]
    refine this.trans (le_of_eq ?_)
    ring
  · have := coord_err y x z ay az ax ayf azf axf c s (ax * x + ay * y + az * z) d' ηa (ηa + 6 * u32)
      (|x| + |y| + |z|) hay haz hax h2 h3 h1 hη0 hη hc hs (by linarith) hdb hd2 hηd hηd1
    have e : ay * (ax * x + ay * y + az * z) * (1 - c) = ay * ((ax * x + ay * y + az * z) * (1 - c)) := by ring
    rw [e]
    refine this.trans (le_of_eq ?_)
    ring
  · have := coord_err z y x az ax ay azf axf ayf c s (ax * x + ay * y + az * z) d' ηa (ηa + 6 * u32)
      (|x| + |y| + |z|) haz hax hay h3 h1 h2 hη0 hη hc hs (by linarith) hdb hd2 hηd hηd1
    have e : az * (ax * x + ay * y + az * z) * (1 - c) = az * ((ax * x + ay * y + az * z) * (1 - c)) := by ring
    rw [e]
    refine this.trans (le_of_eq ?_)
    ring

/-- **Binary32 3D unified-noise rotation, every jitter and point.** The angle is the binary32
pipeline value `rad` (`unifiedAngle_binary32_error`), `c`/`s` are within `εf` of `cos rad`/`sin rad`,
the computed axis is within `ηa` of the exact unit axis, and every other operation is rounded to
binary32. Each coordinate is then within `M (2 (angleErrBound J + εf) + 12 ηa + 90 u)` of the exact
Rodrigues rotation by `(j - 1) · 90000°`, with `M = |x| + |y| + |z|` and `|j| ≤ J`. -/
theorem rod3_binary32_error (j J x y z ax ay az axf ayf azf c s ηa εf : ℝ) (hJ : |j| ≤ J)
    (hax : |ax| ≤ 1) (hay : |ay| ≤ 1) (haz : |az| ≤ 1)
    (h1 : |axf - ax| ≤ ηa) (h2 : |ayf - ay| ≤ ηa) (h3 : |azf - az| ≤ ηa)
    (hη0 : 0 ≤ ηa) (hη : ηa ≤ 1 / 1000) (hεf1 : εf ≤ 1)
    (hc : |c - Real.cos (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf)
    (hs : |s - Real.sin (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf) :
    let rad := fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180)
    let d' := fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z))
    let fac := fl32 (d' * fl32 (1 - c))
    let B := (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 12 * ηa + 90 * u32)
    |fl32 (fl32 (fl32 (x * c) + fl32 (fl32 (fl32 (ayf * z) - fl32 (azf * y)) * s)) + fl32 (axf * fac)) -
        (rod3 (unifiedAngle j) ax ay az x y z).1| ≤ B ∧
    |fl32 (fl32 (fl32 (y * c) + fl32 (fl32 (fl32 (azf * x) - fl32 (axf * z)) * s)) + fl32 (ayf * fac)) -
        (rod3 (unifiedAngle j) ax ay az x y z).2.1| ≤ B ∧
    |fl32 (fl32 (fl32 (z * c) + fl32 (fl32 (fl32 (axf * y) - fl32 (ayf * x)) * s)) + fl32 (azf * fac)) -
        (rod3 (unifiedAngle j) ax ay az x y z).2.2| ≤ B := by
  intro rad d' fac B
  have hθ := unifiedAngle_binary32_error j J hJ
  have hεf : 0 ≤ εf := (abs_nonneg _).trans hc
  have hcb : |c| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub c (Real.cos rad)
    have h2 := Real.abs_cos_le_one rad
    linarith
  have hsb : |s| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub s (Real.sin rad)
    have h2 := Real.abs_sin_le_one rad
    linarith
  obtain ⟨p1, p2, p3⟩ := rod3_binary32_pipeline_error x y z ax ay az axf ayf azf c s ηa hax hay haz
    h1 h2 h3 hη0 hη hcb hsb
  have hM := add_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) (abs_nonneg z)
  have key := rod3_error (unifiedAngle j) rad c s ax ay az x y z _ _ _ (angleErrBound J) εf
    ((|x| + |y| + |z|) * (12 * ηa + 90 * u32)) hθ hc hs p1 p2 p3
  have hδ : 0 ≤ angleErrBound J + εf := by
    have := (abs_nonneg _).trans hθ
    linarith
  have mulle : ∀ a b : ℝ, |a| ≤ 1 → |a * b| ≤ |b| := by
    intro a b ha
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have hd : |ax * x + ay * y + az * z| ≤ |x| + |y| + |z| := by
    have e1 := mulle ax x hax
    have e2 := mulle ay y hay
    have e3 := mulle az z haz
    have := abs_add_le (ax * x + ay * y) (az * z)
    have := abs_add_le (ax * x) (ay * y)
    linarith
  have crs : ∀ a b p q : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * p - b * q| ≤ |p| + |q| := by
    intro a b p q ha hb
    have := mulle a p ha
    have := mulle b q hb
    have := abs_sub (a * p) (b * q)
    linarith
  have dd : ∀ a : ℝ, |a| ≤ 1 → |a * (ax * x + ay * y + az * z)| ≤ |x| + |y| + |z| := by
    intro a ha
    have := mulle a (ax * x + ay * y + az * z) ha
    linarith
  obtain ⟨k1, k2, k3⟩ := key
  have f1 := mul_le_mul_of_nonneg_right
    (show |x| + |ay * z - az * y| + |ax * (ax * x + ay * y + az * z)| ≤ 2 * (|x| + |y| + |z|) by
      have := crs ay az z y hay haz; have := dd ax hax; linarith) hδ
  have f2 := mul_le_mul_of_nonneg_right
    (show |y| + |az * x - ax * z| + |ay * (ax * x + ay * y + az * z)| ≤ 2 * (|x| + |y| + |z|) by
      have := crs az ax x z haz hax; have := dd ay hay; linarith) hδ
  have f3 := mul_le_mul_of_nonneg_right
    (show |z| + |ax * y - ay * x| + |az * (ax * x + ay * y + az * z)| ≤ 2 * (|x| + |y| + |z|) by
      have := crs ax ay y x hax hay; have := dd az haz; linarith) hδ
  refine ⟨?_, ?_, ?_⟩
  · refine k1.trans ?_; show _ ≤ (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 12 * ηa + 90 * u32)
    nlinarith [f1]
  · refine k2.trans ?_; show _ ≤ (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 12 * ηa + 90 * u32)
    nlinarith [f2]
  · refine k3.trans ?_; show _ ≤ (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 12 * ηa + 90 * u32)
    nlinarith [f3]

theorem fl32_one : fl32 1 = 1 := by
  unfold fl32
  simp
  have : (2:ℝ) ^ 23 = ((2 ^ 23 : ℤ) : ℝ) := by norm_num
  rw [this, round_intCast]
  norm_num

theorem fl32_zero : fl32 0 = 0 := by simp [fl32]

/-- The exact unit axis `(0.1, 1, 0) / √1.01` of `unifiednoise3d`. -/
noncomputable def unifiedAxisL : ℝ := Real.sqrt (101 / 100)

theorem unifiedAxisL_bounds : 1.0049 < unifiedAxisL ∧ unifiedAxisL < 1.005 := by
  have h : unifiedAxisL ^ 2 = 101 / 100 := by
    unfold unifiedAxisL; rw [Real.sq_sqrt (by norm_num)]
  have h0 : 0 ≤ unifiedAxisL := Real.sqrt_nonneg _
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- The computed axis of `unifiedRotate3dBinary32` (`(0.1, 1, 0)` normalised in binary32) is within
`5 u` of the exact unit axis in every component. -/
theorem unifiedAxis_binary32_error :
    let ax0 := fl32 (1 / 10)
    let t2 := fl32 (fl32 (fl32 (ax0 * ax0) + fl32 (fl32 1 * fl32 1)) + fl32 (0 * 0))
    let len := fl32 (Real.sqrt t2)
    let inv := fl32 (1 / len)
    |fl32 (ax0 * inv) - (1 / 10) / unifiedAxisL| ≤ 5 * u32 ∧
      |fl32 (fl32 1 * inv) - 1 / unifiedAxisL| ≤ 5 * u32 := by
  intro ax0 t2 len inv
  have hu := u32_pos
  have hu1 := u32_le
  obtain ⟨hL1, hL2⟩ := unifiedAxisL_bounds
  have hLsq : unifiedAxisL ^ 2 = 101 / 100 := by
    unfold unifiedAxisL; rw [Real.sq_sqrt (by norm_num)]
  set L := unifiedAxisL with hL
  have ha0 : |ax0 - 1 / 10| ≤ u32 / 10 := by
    have := fl32_error (1 / 10 : ℝ)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 10)] at this
    linarith
  have q1 := fl_mul_err (1 / 10) (1 / 10) ax0 ax0 (u32 / 10) (u32 / 10) (1 / 10) (1 / 10) ha0 ha0
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  have q1' : |fl32 (ax0 * ax0) - 1 / 100| ≤ 4 / 100 * u32 := by
    refine (le_of_eq_of_le (by norm_num) q1).trans ?_
    nlinarith [mul_nonneg hu.le hu.le]
  have h11 : fl32 (fl32 1 * fl32 1) = 1 := by rw [fl32_one]; simpa using fl32_one
  have h00 : fl32 (0 * 0 : ℝ) = 0 := by simp [fl32_zero]
  have t1 := fl_add_err (1 / 100) 1 (fl32 (ax0 * ax0)) 1 (4 / 100 * u32) 0 (1 / 100) 1 q1'
    (by simp) (by norm_num) (by norm_num)
  have t1' : |fl32 (fl32 (ax0 * ax0) + 1) - 101 / 100| ≤ 11 / 10 * u32 := by
    refine (le_of_eq_of_le (by norm_num) t1).trans ?_
    nlinarith [mul_nonneg hu.le hu.le]
  have t2e : t2 = fl32 (fl32 (fl32 (ax0 * ax0) + 1) + 0) := by
    simp only [t2, h11, h00]
  have t2' : |t2 - 101 / 100| ≤ 22 / 10 * u32 := by
    rw [t2e]
    have := fl_add_err (101 / 100) 0 (fl32 (fl32 (ax0 * ax0) + 1)) 0 (11 / 10 * u32) 0 (101 / 100) 0
      t1' (by simp) (by norm_num) (by simp)
    refine (le_of_eq_of_le (by norm_num) this).trans ?_
    nlinarith [mul_nonneg hu.le hu.le]
  have ht2lo : 1 ≤ t2 := by
    have := (abs_le.mp t2').1; nlinarith
  have ht2hi : t2 ≤ 1.02 := by
    have := (abs_le.mp t2').2; nlinarith
  set sq := Real.sqrt t2 with hsq
  have hsq2 : sq ^ 2 = t2 := Real.sq_sqrt (by linarith)
  have hsq1 : 1 ≤ sq := by
    rw [hsq]; exact Real.one_le_sqrt.mpr ht2lo
  have hsq0 : 0 ≤ sq := by linarith
  have hsd : |sq - L| ≤ 11 / 10 * u32 := by
    have key : (sq - L) * (sq + L) = t2 - 101 / 100 := by nlinarith
    have habs : |sq - L| * (sq + L) = |t2 - 101 / 100| := by
      have h0 : |sq + L| = sq + L := abs_of_pos (by linarith)
      rw [← key, abs_mul, h0]
    nlinarith [abs_nonneg (sq - L)]
  have hsU : sq ≤ 1.0062 := by
    have := (abs_le.mp hsd).2; nlinarith
  have hlen : |len - L| ≤ 22 / 10 * u32 := by
    have h1 := fl32_error sq
    rw [abs_of_nonneg hsq0] at h1
    have : |len - L| ≤ |len - sq| + |sq - L| := by
      have := abs_add_le (len - sq) (sq - L); simpa using this
    nlinarith
  have hlenlo : 1 ≤ len := by
    have := (abs_le.mp hlen).1; nlinarith
  have hlenpos : 0 < len := by linarith
  have hlL : 1 ≤ len * L := by nlinarith
  have hinv1 : |1 / len - 1 / L| ≤ 22 / 10 * u32 := by
    have e : 1 / len - 1 / L = (L - len) / (len * L) := by field_simp
    rw [e, abs_div, abs_of_pos (show 0 < len * L by linarith), div_le_iff₀ (by linarith)]
    calc |L - len| = |len - L| := abs_sub_comm _ _
      _ ≤ 22 / 10 * u32 := hlen
      _ ≤ 22 / 10 * u32 * (len * L) := le_mul_of_one_le_right (by positivity) hlL
  have hinv : |inv - 1 / L| ≤ 32 / 10 * u32 := by
    have h1 := fl32_error (1 / len)
    have hle : |1 / len| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      rw [div_le_one hlenpos]; exact hlenlo
    have : |inv - 1 / L| ≤ |inv - 1 / len| + |1 / len - 1 / L| := by
      have := abs_add_le (inv - 1 / len) (1 / len - 1 / L); simpa using this
    have := mul_le_mul_of_nonneg_left hle hu.le
    linarith
  have hLinv : 1 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hLinv0 : 0 < 1 / L := by positivity
  have hLinv2 : 1 / L ≤ 0.9952 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hinvB : |inv| ≤ 1.0001 := by
    have := abs_sub_abs_le_abs_sub inv (1 / L)
    rw [abs_of_pos hLinv0] at this
    nlinarith
  constructor
  · have h1 := fl32_error (ax0 * inv)
    have hax0 : |ax0| ≤ 0.1001 := by
      have := abs_sub_abs_le_abs_sub ax0 (1 / 10)
      have h : |(1 / 10 : ℝ)| = 1 / 10 := abs_of_pos (by norm_num)
      rw [h] at this; nlinarith
    have hprod : |ax0 * inv - 1 / 10 / L| ≤ 5 / 10 * u32 := by
      have e : ax0 * inv - 1 / 10 / L = ax0 * (inv - 1 / L) + (ax0 - 1 / 10) * (1 / L) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hLinv0]
      have a1 : |ax0| * |inv - 1 / L| ≤ 0.1001 * (32 / 10 * u32) :=
        mul_le_mul hax0 hinv (abs_nonneg _) (by norm_num)
      have a2 : |ax0 - 1 / 10| * (1 / L) ≤ u32 / 10 * 1 :=
        mul_le_mul ha0 hLinv hLinv0.le (by positivity)
      nlinarith
    have hb : |ax0 * inv| ≤ 0.2 := by
      rw [abs_mul]; nlinarith [abs_nonneg ax0, abs_nonneg inv]
    have h2 := mul_le_mul_of_nonneg_left hb hu.le
    have h3 := abs_add_le (fl32 (ax0 * inv) - ax0 * inv) (ax0 * inv - 1 / 10 / L)
    have h4 : fl32 (ax0 * inv) - ax0 * inv + (ax0 * inv - 1 / 10 / L) = fl32 (ax0 * inv) - 1 / 10 / L := by ring
    rw [h4] at h3
    linarith
  · have h11' : fl32 1 = 1 := fl32_one
    rw [h11', one_mul]
    have h1 := fl32_error inv
    have : |fl32 inv - 1 / L| ≤ |fl32 inv - inv| + |inv - 1 / L| := by
      have := abs_add_le (fl32 inv - inv) (inv - 1 / L); simpa using this
    have := mul_le_mul_of_nonneg_left hinvB hu.le
    linarith

/-- **End-to-end binary32 error of `unifiedRotate3dBinary32`.** With the axis computed in binary32
from `(0.1, 1, 0)` (as the pipeline does), the angle computed as in `unifiedAngle_binary32_error`,
and `cosf`/`sinf` within `εf ≤ 1`, every rotated coordinate is within
`M (2 (angleErrBound J + εf) + 150 u)` of the exact rotation `rod3 (unifiedAngle j) unifiedAxis`, for
every jitter `|j| ≤ J` and every point, with `M = |x| + |y| + |z|`. -/
theorem unified3d_binary32_error (j J x y z c s εf : ℝ) (hJ : |j| ≤ J) (hεf1 : εf ≤ 1)
    (hc : |c - Real.cos (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf)
    (hs : |s - Real.sin (fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180))| ≤ εf) :
    let ax0 := fl32 (1 / 10)
    let t2 := fl32 (fl32 (fl32 (ax0 * ax0) + fl32 (fl32 1 * fl32 1)) + fl32 (0 * 0))
    let len := fl32 (Real.sqrt t2)
    let inv := fl32 (1 / len)
    let axf := fl32 (ax0 * inv)
    let ayf := fl32 (fl32 1 * inv)
    let azf := fl32 (0 * inv)
    let d' := fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z))
    let fac := fl32 (d' * fl32 (1 - c))
    let B := (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 150 * u32)
    |fl32 (fl32 (fl32 (x * c) + fl32 (fl32 (fl32 (ayf * z) - fl32 (azf * y)) * s)) + fl32 (axf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).1| ≤ B ∧
    |fl32 (fl32 (fl32 (y * c) + fl32 (fl32 (fl32 (azf * x) - fl32 (axf * z)) * s)) + fl32 (ayf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.1| ≤ B ∧
    |fl32 (fl32 (fl32 (z * c) + fl32 (fl32 (fl32 (axf * y) - fl32 (ayf * x)) * s)) + fl32 (azf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.2| ≤ B := by
  intro ax0 t2 len inv axf ayf azf d' fac B
  have hu := u32_pos
  have hu1 : u32 ≤ 1 / 5000 := by unfold u32; norm_num
  obtain ⟨hax, hay⟩ := unifiedAxis_binary32_error
  obtain ⟨hL1, hL2⟩ := unifiedAxisL_bounds
  have hL : unifiedAxisL = Real.sqrt (101 / 100) := rfl
  have hLpos : 0 < unifiedAxisL := by linarith
  have h1 : |axf - unifiedAxis.1| ≤ 5 * u32 := by
    simpa [unifiedAxis, hL, axf, ax0, t2, len, inv] using hax
  have h2 : |ayf - unifiedAxis.2.1| ≤ 5 * u32 := by
    simpa [unifiedAxis, hL, ayf, ax0, t2, len, inv] using hay
  have h3 : |azf - unifiedAxis.2.2| ≤ 5 * u32 := by
    have : azf = 0 := by simp [azf, fl32_zero]
    simp [this, unifiedAxis]; positivity
  have b1 : |unifiedAxis.1| ≤ 1 := by
    simp only [unifiedAxis]
    rw [abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    rw [← hL]; linarith
  have b2 : |unifiedAxis.2.1| ≤ 1 := by
    simp only [unifiedAxis]
    rw [abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    rw [← hL]; linarith
  have b3 : |unifiedAxis.2.2| ≤ 1 := by simp [unifiedAxis]
  have := rod3_binary32_error j J x y z unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 axf ayf azf c s
    (5 * u32) εf hJ b1 b2 b3 h1 h2 h3 (by positivity) (by linarith) hεf1 hc hs
  have hB : (|x| + |y| + |z|) * (2 * (angleErrBound J + εf) + 12 * (5 * u32) + 90 * u32) = B := by
    simp only [B]; ring
  simpa [hB] using this

end MtlxSpec
