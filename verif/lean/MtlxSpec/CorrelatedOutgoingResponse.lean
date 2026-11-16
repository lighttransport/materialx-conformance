import MtlxSpec.AnisotropicMaskHomogeneity

/-! Unit-half correlations for ideal anisotropic outgoing Smith roots.
SPEC: MaterialX.PBRSpec.md L319-350
Decoded views need not have exact unit length. These identities constrain ideal
real vectors, not finite native directions or their execution error reserves.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem reflected_normSq_unitHalf (view half : Vec) (hh : dot half half=1) :
    dot (reflected view half) (reflected view half)=dot view view := by
  have he : reflected view half=fun i => (2*dot view half)*half i+(-1)*view i := by
    funext i;simp only [reflected];ring
  rw [he,dot_linear,hh]
  ring

theorem transmitted_normSq_unitHalf (eta : ℝ) (view half : Vec) (hh : dot half half=1)
    (hg : 0≤1-eta^2*(1-(dot view half)^2)) :
    dot (transmitted eta view half) (transmitted eta view half)=1+eta^2*(dot view view-1) := by
  have hl := dot_linear view half (snellScale eta (dot view half)) (-eta)
  change dot (fun i => snellScale eta (dot view half)*half i-eta*view i)
    (fun i => snellScale eta (dot view half)*half i-eta*view i)=_
  simp only [neg_mul,sub_eq_add_neg] at hl ⊢
  rw [hl,hh]
  unfold snellScale
  nlinarith [snellRoot_sq eta (dot view half) hg]

theorem anisotropicRoot_from_normSq (ax ay x y z m q : ℝ) (hq : x^2+y^2+z^2=q) :
    anisotropicRoot ax ay x y z=
      Real.sqrt (m*q+(ax^2-m)*x^2+(ay^2-m)*y^2+(1-m)*z^2) := by
  unfold anisotropicRoot
  congr 1
  rw [← hq]
  ring

def outgoingCorrelationPivot (ax ay : Bits) : Bits :=
  (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits

def outgoingViewNormSqExpr : Expr :=
  .add (.add (exprSquare (.var 4)) (exprSquare (.var 5))) (exprSquare (.var 6))

def outgoingTransmissionNormSqExpr : Expr :=
  .add exprOne (.mul (exprSquare (.var 2)) (.sub outgoingViewNormSqExpr exprOne))

def correlatedOutgoingRootExpr (base : Nat) (q : Expr) (m : Bits) : Expr :=
  .sqrt (.add (.add (.add (.mul (.lit m) q)
    (.mul (.sub (exprSquare (.var 0)) (.lit m)) (exprSquare (.var base))))
    (.mul (.sub (exprSquare (.var 1)) (.lit m)) (exprSquare (.var (base+1)))))
    (.mul (.sub exprOne (.lit m)) (exprSquare (.var (base+2)))))

def correlatedOutgoingMaskExpr (base : Nat) (q : Expr) (m : Bits) : Expr :=
  let cv := Expr.var 6
  let cl := Expr.var (base+2)
  let rv := anisotropicRootExpr 4
  let rl := correlatedOutgoingRootExpr base q m
  .ifLE0 cl exprZero (.divide (.mul cl (.add cv rv)) (.add (.mul cv rl) (.mul cl rv)))

def correlatedJointResponseExpr (m : Bits) : Expr :=
  .add (.mul anisotropicFresnelExpr (correlatedOutgoingMaskExpr 7 outgoingViewNormSqExpr m))
    (.mul (.sub exprOne anisotropicFresnelExpr)
      (correlatedOutgoingMaskExpr 10 outgoingTransmissionNormSqExpr m))

def correlatedDifferenceResponseExpr (m : Bits) : Expr :=
  let r := correlatedOutgoingMaskExpr 7 outgoingViewNormSqExpr m
  let t := correlatedOutgoingMaskExpr 10 outgoingTransmissionNormSqExpr m
  .add r (.mul (.sub exprOne anisotropicFresnelExpr) (.sub t r))

theorem correlatedOutgoingRootExpr_real (base : Nat) (q : Expr) (m : Bits) (env : Nat → ℝ)
    (hq : (env base)^2+(env (base+1))^2+(env (base+2))^2=q.real env) :
    (correlatedOutgoingRootExpr base q m).real env=
      anisotropicRoot (env 0) (env 1) (env base) (env (base+1)) (env (base+2)) := by
  simp only [correlatedOutgoingRootExpr,Expr.real,exprSquare_real,exprOne_real]
  exact (anisotropicRoot_from_normSq _ _ _ _ _ _ _ hq).symm

theorem correlatedOutgoingMaskExpr_real (base : Nat) (q : Expr) (m : Bits) (env : Nat → ℝ)
    (hq : (env base)^2+(env (base+1))^2+(env (base+2))^2=q.real env) :
    (correlatedOutgoingMaskExpr base q m).real env=(anisotropicMaskExpr base).real env := by
  simp only [correlatedOutgoingMaskExpr,Expr.real,exprZero_real,
    correlatedOutgoingRootExpr_real base q m env hq,anisotropicRootExpr_real,
    anisotropicMaskExpr_real,anisotropicMask]

theorem correlatedJointResponseExpr_real (m : Bits) (env : Nat → ℝ)
    (hr : (env 7)^2+(env 8)^2+(env 9)^2=outgoingViewNormSqExpr.real env)
    (ht : (env 10)^2+(env 11)^2+(env 12)^2=outgoingTransmissionNormSqExpr.real env) :
    (correlatedJointResponseExpr m).real env=anisotropicJointResponseExpr.real env := by
  simp only [correlatedJointResponseExpr,anisotropicJointResponseExpr,Expr.real,
    correlatedOutgoingMaskExpr_real 7 _ m env hr,correlatedOutgoingMaskExpr_real 10 _ m env ht,
    anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr]

theorem correlatedDifferenceResponseExpr_real (m : Bits) (env : Nat → ℝ) :
    (correlatedDifferenceResponseExpr m).real env=(correlatedJointResponseExpr m).real env := by
  simp only [correlatedDifferenceResponseExpr,correlatedJointResponseExpr,Expr.real,exprOne_real]
  ring

theorem preparedRawOutgoingNorms (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hh : dot half half=1) (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    let env := preparedResponseRealEnv (preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
      (reflected view.realVector half) (transmitted (value eta) view.realVector half))
    (env 7)^2+(env 8)^2+(env 9)^2=outgoingViewNormSqExpr.real env ∧
    (env 10)^2+(env 11)^2+(env 12)^2=outgoingTransmissionNormSqExpr.real env := by
  have hr := reflected_normSq_unitHalf view.realVector half hh
  have ht := transmitted_normSq_unitHalf (value eta) view.realVector half hh hg
  constructor
  · simpa [preparedResponseRealEnv,preparedIdealResponseScalars,outgoingViewNormSqExpr,
      exprSquare_real,Expr.real,dot,pow_two,BitVec3.realVector] using hr
  · simpa [preparedResponseRealEnv,preparedIdealResponseScalars,outgoingTransmissionNormSqExpr,
      outgoingViewNormSqExpr,exprSquare_real,Expr.real,exprOne_real,dot,pow_two,BitVec3.realVector] using ht

end MtlxSpec.Certified
