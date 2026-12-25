import MtlxSpec.Extension.LightBsdfTransmit
import MtlxSpec.Extension.LightBsdfWalkReverse

/-! EXT-SUPPORT: EXT-003 — the direction factors of the microsurface walk read backwards.

At a collision the walk multiplies the collision rate of the arriving segment, the visible-normal
density `D (from·n) / P` and the Jacobian of the reflection or refraction. The projected area `P` is
the rate times `|z|` of the arriving direction (`rate_mul_cos`), so the rate cancels and the factor
is a term shared by both directions, times `n² / |z|` (`reflect_vertex`, `refract_vertex`). Along a
path with any number of collisions these terms telescope to the cosines and indices at the two ends
(`rev_eq`). Together with the heights of `LightBsdfWalkReverse`, the density of one path satisfies
`n_o² f' = n_i² f` (`path_reciprocal`).

Not here: the integral over heights and directions that sums the paths into a BSDF, and the proof
that the sampler has these densities for views below the horizon (`LightBsdfHalfDensity` assumes a
view above it). -/

namespace MtlxSpec.LightBsdf.WalkPath
open Real WalkReverse

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Projected area.** For a unit direction `w` with
`w_z = z ≠ 0` and stretched length `W`, the projected area seen from `-w`, `(W - z) / 2`, is the
collision rate of `w` times `|z|`. -/
theorem rate_mul_cos (W z : ℝ) (hz : z ≠ 0) :
    rate ⟨(W / |z| - 1) / 2, decide (0 < z)⟩ * |z| = (W - z) / 2 := by
  rcases lt_or_gt_of_ne hz with h | h
  · have : ¬ 0 < z := not_lt.2 h.le
    simp only [rate, this, decide_false, Bool.false_eq_true, ite_false, abs_of_neg h]
    field_simp; ring
  · simp only [rate, h, decide_true, ite_true, abs_of_pos h]
    field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. **A reflection.** Rate, visible-normal density, Fresnel
value and reflection Jacobian `1 / (4 c)` give `D F / (4 z)`, with `z` the arriving cosine. -/
theorem reflect_vertex {r z c D F : ℝ} (hr : r ≠ 0) (hz : z ≠ 0) (hc : c ≠ 0) :
    r * (D * c / (r * z)) * F * (1 / (4 * c)) = D * F / 4 / z := by
  field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. **A refraction** from index `ni` to `nt`, with cosines
`ci` and `ct` to the normal. Forward and reversed factor share everything but `nt² / z` against
`ni² / z'`, and the Fresnel values agree. -/
theorem refract_vertex {r r' z z' ci ct ni nt D F : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (hz : z ≠ 0)
    (hz' : z' ≠ 0) :
    let K := D * (1 - F) * ci * ct / (ni * ci - nt * ct) ^ 2
    r * (D * ci / (r * z)) * (1 - F) * (nt ^ 2 * ct / (ni * ci - nt * ct) ^ 2) = K * nt ^ 2 / z ∧
      r' * (D * ct / (r' * z')) * (1 - F) * (ni ^ 2 * ci / (nt * ct - ni * ci) ^ 2) =
        K * ni ^ 2 / z' := by
  have e : (nt * ct - ni * ci) ^ 2 = (ni * ci - nt * ct) ^ 2 := by ring
  intro K
  simp only [K, e]
  constructor <;> field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. One collision: the factor `K` shared by both directions,
and the index `n` and cosine `z` of the direction that leaves it. -/
structure Vertex where
  K : ℝ
  n : ℝ
  z : ℝ

/-- SPEC: MaterialX.PBRSpec.md L375-389. Direction factor of a path that starts with index `n` and
cosine `z`. -/
noncomputable def fwd (n z : ℝ) : List Vertex → ℝ
  | [] => 1
  | v :: l => v.K * v.n ^ 2 / z * fwd v.n v.z l

/-- SPEC: MaterialX.PBRSpec.md L375-389. The same collisions read backwards. -/
noncomputable def rev (n z : ℝ) : List Vertex → ℝ
  | [] => 1
  | v :: l => v.K * n ^ 2 / v.z * rev v.n v.z l

/-- SPEC: MaterialX.PBRSpec.md L375-389. Index and cosine of the last direction. -/
def final (n z : ℝ) : List Vertex → ℝ × ℝ
  | [] => (n, z)
  | v :: l => final v.n v.z l

private theorem final_ne (l : List Vertex) (n z : ℝ) (hn : n ≠ 0) (hz : z ≠ 0)
    (h : ∀ v ∈ l, v.n ≠ 0 ∧ v.z ≠ 0) : (final n z l).1 ≠ 0 ∧ (final n z l).2 ≠ 0 := by
  induction l generalizing n z with
  | nil => exact ⟨hn, hz⟩
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := h v (by simp)
    exact ih _ _ h1 h2 fun w hw => h w (by simp [hw])

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The direction factors telescope**, for any number of
collisions. -/
theorem rev_eq (l : List Vertex) (n z : ℝ) (hn : n ≠ 0) (hz : z ≠ 0)
    (h : ∀ v ∈ l, v.n ≠ 0 ∧ v.z ≠ 0) :
    rev n z l = fwd n z l * (n ^ 2 / (final n z l).1 ^ 2) * (z / (final n z l).2) := by
  induction l generalizing n z with
  | nil => simp [rev, fwd, final, hn, hz]
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := h v (by simp)
    have h' : ∀ w ∈ l, w.n ≠ 0 ∧ w.z ≠ 0 := fun w hw => h w (by simp [hw])
    have hf := final_ne l v.n v.z h1 h2 h'
    simp only [rev, fwd, final]
    rw [ih _ _ h1 h2 h']
    have a := hf.1
    have b := hf.2
    field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. **One path is reciprocal.** `p` gives its heights, one run
per side, and `l` its collisions. With `f` the density per projected cosine of the last direction
and `f'` that of the reversed path, `n_o² f' = n_i² f`. -/
theorem path_reciprocal (p : List (List (Dir × ℝ))) (l : List Vertex) (n z : ℝ) (hp : Below 0 p)
    (hend : endOf 0 p = 0) (hn : n ≠ 0) (hz : z ≠ 0) (h : ∀ v ∈ l, v.n ≠ 0 ∧ v.z ≠ 0) :
    (final n z l).1 ^ 2 * (rruns 0 p * rev n z l / z) =
      n ^ 2 * (runs 0 p * fwd n z l / (final n z l).2) := by
  obtain ⟨a, b⟩ := final_ne l n z hn hz h
  rw [runs_reverse_closed p hp hend, rev_eq l n z hn hz h]
  field_simp

end MtlxSpec.LightBsdf.WalkPath
