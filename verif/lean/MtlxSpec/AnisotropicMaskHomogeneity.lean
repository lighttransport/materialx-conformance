import MtlxSpec.InlineHalfTransmission

/-! Positive scaling removes ideal outgoing normalization from Smith masks.
SPEC: MaterialX.PBRSpec.md L319-350
This is a real arithmetic identity, not a finite execution reassociation claim.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000

theorem anisotropicMask_outgoing_scale (ax ay vx vy cv x y z s : ℝ) (hs : 0<s) :
    anisotropicMask ax ay vx vy cv (s*x) (s*y) (s*z)=
      anisotropicMask ax ay vx vy cv x y z := by
  have hz : s*z≤0 ↔ z≤0 := by
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos hs (lt_of_not_ge hn))
    · exact mul_nonpos_of_nonneg_of_nonpos hs.le
  simp only [anisotropicMask,hz,anisotropicRoot_scale ax ay x y z s hs.le]
  split_ifs
  · rfl
  · have hn : s*z*(cv+anisotropicRoot ax ay vx vy cv)=s*(z*(cv+anisotropicRoot ax ay vx vy cv)) := by ring
    have hd : cv*(s*anisotropicRoot ax ay x y z)+s*z*anisotropicRoot ax ay vx vy cv=
        s*(cv*anisotropicRoot ax ay x y z+z*anisotropicRoot ax ay vx vy cv) := by ring
    rw [hn,hd,mul_div_mul_left _ _ hs.ne']

theorem anisotropicMask_normalized (ax ay vx vy cv : ℝ) (v : Vec) :
    anisotropicMask ax ay vx vy cv (normalizedReal v 0) (normalizedReal v 1) (-(normalizedReal v 2))=
      anisotropicMask ax ay vx vy cv (v 0) (v 1) (-(v 2)) := by
  have hn : 0≤dot v v := by unfold dot;nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  by_cases hp : 0<dot v v
  · have hs : 0<(sqrt (dot v v))⁻¹ := inv_pos.mpr (sqrt_pos.mpr hp)
    convert anisotropicMask_outgoing_scale ax ay vx vy cv (v 0) (v 1) (-(v 2)) _ hs using 1 <;>
      simp only [normalizedReal,div_eq_mul_inv] <;> congr 1 <;> ring
  · have hz : dot v v=0 := le_antisymm (le_of_not_gt hp) hn
    have h2 : v 2=0 := by unfold dot at hz;nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
    simp [normalizedReal,hz,h2,anisotropicMask]

end MtlxSpec.Certified
