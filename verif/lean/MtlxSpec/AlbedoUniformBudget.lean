import MtlxSpec.AlbedoUniformCell

namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Nonnegative incidence includes the degenerate cap boundary v=1. The
normalized zero vector uses real division's total semantics at that boundary. -/
theorem anisotropicCapHalf_incidence_nonneg (ax ay : ℝ) (view : Vec) (hv : 0 < view 2)
    (u v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ dot view (anisotropicCapHalf ax ay view u v) := by
  let sv := anisoAxes ax ay view
  let l := sqrt (dot sv sv)
  let s := normalizedReal sv
  let cap := capSample s u v
  let r := capRaw s cap
  let a := anisoAxes ax ay r
  have hl : 0 < l := Real.sqrt_pos.mpr (dot_self_pos_of_z sv (by simpa [sv] using hv))
  have hs : dot s s = 1 := stretchedView_unit ax ay view hv
  have hsz : 0 < s 2 := stretchedView_z_pos ax ay view hv
  have hsz1 : s 2 ≤ 1 := view_z_le_one s hs
  have hz : -1 ≤ capZ (s 2) v ∧ capZ (s 2) v ≤ 1 := by
    rw [capZ_eq]
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ 1+s 2) hv0,
      mul_nonneg (by linarith : 0 ≤ 1+s 2) (by linarith : 0 ≤ 1-v)]
  have hc : dot cap cap = 1 := capPoint_unit _ _ hz.1 hz.2
  have hrz : 0 ≤ r 2 := by
    change 0 ≤ capZ (s 2) v+s 2
    rw [capZ_eq]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1+s 2) (by linarith : 0 ≤ 1-v)]
  have hraw : anisotropicCapRaw ax ay view u v = a := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact max_eq_left hrz
  have hq : 0 ≤ dot r r := by
    unfold dot
    nlinarith [sq_nonneg (r 0),sq_nonneg (r 1),sq_nonneg (r 2)]
  have hi : dot s r = 1+dot s cap := by
    change s 0*(cap 0+s 0)+s 1*(cap 1+s 1)+s 2*(cap 2+s 2)=1+dot s cap
    have he : s 0*(cap 0+s 0)+s 1*(cap 1+s 1)+s 2*(cap 2+s 2)=dot s cap+dot s s := by
      unfold dot; ring
    rw [he,hs]; ring
  have hinc : 0 ≤ dot s r := by
    rw [hi]
    have hn := capRaw_norm s cap hs hc
    change dot r r = 2*(1+dot s cap) at hn
    linarith
  have hadj : dot view a = l*dot s r := by
    dsimp [a]
    rw [anisoAxes_adjoint]
    change dot sv r = l*dot (normalizedReal sv) r
    rw [dot_normalizedReal_left]
    change dot sv r = l*(dot sv r/l)
    field_simp
  unfold anisotropicCapHalf
  rw [hraw,dot_normalizedReal_right,hadj]
  exact div_nonneg (mul_nonneg hl.le hinc) (Real.sqrt_nonneg _)

end MtlxSpec.Transport

namespace MtlxSpec.Certified
open Binary32 MtlxSpec.Transport
set_option maxHeartbeats 3000000

theorem uniformAlbedoResponse_unit (mu alpha eta u v : ℝ) (hm : 0 < mu) (he : 0 ≤ eta)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ uniformAlbedoResponse mu alpha eta u v ∧ uniformAlbedoResponse mu alpha eta u v ≤ 1 := by
  let env := albedoStageEnv (albedoCellEnv mu alpha eta u v) u
  have hhalf : albedoStageHalf env = anisotropicCapHalf alpha alpha (albedoView mu) u v := by
    funext k
    fin_cases k <;> rfl
  have hinc := anisotropicCapHalf_incidence_nonneg alpha alpha (albedoView mu) hm u v hv0 hv1
  have hc : 0 ≤ albedoPhysicalScalars env 3 := by
    change 0 ≤ dot (albedoView mu) (albedoStageHalf env)
    rwa [hhalf]
  have hb := anisotropicPowerExpr_real_budget (albedoPhysicalScalars env) he hc hm
  change 0 ≤ preparedPhysicalAlbedoResponse (albedoPhysicalScalars env) ∧
    preparedPhysicalAlbedoResponse (albedoPhysicalScalars env) ≤ 1
  simpa only [← preparedPhysicalAlbedoResponse_expr,anisotropicJointResponseExpr,Expr.real]
    using And.intro (add_nonneg hb.1 hb.2.1) hb.2.2

end MtlxSpec.Certified
