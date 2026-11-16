import MtlxSpec.HalfExpressionJetBounds

/-! Inline existing Snell schedules into actual half-coordinate expressions.
SPEC: MaterialX.PBRSpec.md L319-350
Substitution preserves real semantics. Regular transmission retains a strict
whole-cell discriminant check; critical and TIR cells are not differentiated.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def Expr.substitute (vars : Nat → Expr) : Expr → Expr
  | .var i => vars i
  | .lit v => .lit v
  | .neg a => .neg (a.substitute vars)
  | .add a b => .add (a.substitute vars) (b.substitute vars)
  | .sub a b => .sub (a.substitute vars) (b.substitute vars)
  | .mul a b => .mul (a.substitute vars) (b.substitute vars)
  | .inv a => .inv (a.substitute vars)
  | .divide a b => .divide (a.substitute vars) (b.substitute vars)
  | .sqrt a => .sqrt (a.substitute vars)
  | .ifLE0 c a b => .ifLE0 (c.substitute vars) (a.substitute vars) (b.substitute vars)

theorem Expr.substitute_real (vars : Nat → Expr) (expr : Expr) (env : Nat → ℝ) :
    (expr.substitute vars).real env=expr.real (fun i => (vars i).real env) := by
  induction expr <;> simp_all [Expr.substitute,Expr.real]

def inlineHalfTransmissionExpr (eta : Bits) (expr : Expr) : Expr :=
  expr.substitute (fun i => if i<6 then .var i else if i=6 then .lit eta else outgoingDotExpr)

theorem outgoingDotExpr_half_real (half : Vec) (view : BitVec3) :
    outgoingDotExpr.real (halfReflectionRealEnv half view)=dot view.realVector half := by
  simp [outgoingDotExpr,Expr.real,halfReflectionRealEnv,dot,BitVec3.realVector,vecComponent]
  ring

theorem inlineHalfTransmissionExpr_real (eta : Bits) (expr : Expr) (half : Vec) (view : BitVec3) :
    (inlineHalfTransmissionExpr eta expr).real (halfReflectionRealEnv half view)=
      expr.real (halfTransmissionRealEnv half view eta) := by
  rw [inlineHalfTransmissionExpr,Expr.substitute_real]
  congr 1
  funext i
  unfold halfTransmissionRealEnv
  split_ifs with h6 hEq
  · simp [h6,Expr.real]
  · simp [h6,hEq,Expr.real]
  · simp [h6,hEq,outgoingDotExpr_half_real]

theorem certifyHalfGeometryJets_domain (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyHalfGeometryJets ax ay view a b j0 j1=some out)
    (v : ℝ) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    0<view.realVector 2 ∧ 0<v ∧ v<1 := by
  have hr := certifyHalfGeometryJets_raw ax ay view a b j0 j1 out h
  have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 out.raw hr v hv
  exact ⟨hd.1,hd.2.1,hd.2.2.1⟩

theorem certifyHalfExpressionJets_value (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (expr : Expr) (out : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 expr=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    out.azimuth.box.value.Contains (expr.real (halfReflectionRealEnv
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view)) := by
  have hs := certifyHalfExpressionJets_sources ax ay view a b j0 j1 expr out h
  have hb := certifyHalfGeometryJets_sound ax ay view a b j0 j1 out.geometry hs.2.1 u v hu hv
  have hc := certifyHalfGeometryJets_correct ax ay view a b j0 j1 out.geometry hs.2.1 u v hu hv
  have he := halfExpressionJetEnv_sound out.geometry.azimuth.components view
    (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) u hs.1 (fun k => (hb k).1) (fun k => (hc k).1)
  have ho := certifyExpressionJets_sound _ expr _ u he.1 he.2 out.azimuth hs.2.2.1
  have hd := certifyHalfGeometryJets_domain ax ay view a b j0 j1 out.geometry hs.2.1 v hv
  have heq : (fun i => (halfExpressionJetEnv (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) view i).value u)=
      halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view := by
    rw [halfExpressionJetEnv_value]
    congr 1
    funext k
    rw [normalizedVectorJets_value,rawHalfAzimuthJets_value ax ay view u v hd.1 hd.2.1.le hd.2.2]
    rfl
  rw [heq] at ho
  rw [← ho.2]
  exact ho.1.1.1

theorem inlineNormalizedTransmission_real (eta : Bits) (half : Vec) (view : BitVec3) (k : Fin 3)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr k)).real (halfReflectionRealEnv half view)=
      normalizedReal (transmitted (value eta) view.realVector half) k := by
  rw [inlineHalfTransmissionExpr_real]
  have hc : halfTransmissionRealEnv half view eta 7=
      dot ![halfTransmissionRealEnv half view eta 3,halfTransmissionRealEnv half view eta 4,halfTransmissionRealEnv half view eta 5]
        ![halfTransmissionRealEnv half view eta 0,halfTransmissionRealEnv half view eta 1,halfTransmissionRealEnv half view eta 2] := by
    simp [halfTransmissionRealEnv,halfReflectionRealEnv,dot,BitVec3.realVector,vecComponent]
  have hs := normalizedTransmissionComponentExpr_real (halfTransmissionRealEnv half view eta) k hc
    (by simpa [halfTransmissionRealEnv] using hg)
  have he : ![half 0,half 1,half 2]=half := by funext i;fin_cases i <;> rfl
  simpa [halfTransmissionRealEnv,halfReflectionRealEnv,BitVec3.realVector,vecComponent,he] using hs

structure HalfTransmissionJetCertificate where
  discriminant : HalfExpressionJetCertificate
  component : HalfExpressionJetCertificate

def certifyHalfTransmissionJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (k : Fin 3) : Option HalfTransmissionJetCertificate := do
  if exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then do
    let d ← certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr)
    if 0<value d.azimuth.box.value.lower then do
      let c ← certifyHalfExpressionJets ax ay view a b j0 j1
        (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr k))
      some ⟨d,c⟩
    else none
  else none

theorem certifyHalfTransmissionJets_sources (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (k : Fin 3) (out : HalfTransmissionJetCertificate)
    (h : certifyHalfTransmissionJets ax ay eta view a b j0 j1 k=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr)=some out.discriminant ∧
    0<value out.discriminant.azimuth.box.value.lower ∧
    certifyHalfExpressionJets ax ay view a b j0 j1
      (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr k))=some out.component := by
  unfold certifyHalfTransmissionJets at h
  split_ifs at h with he
  obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hd,hp,hc⟩

theorem certifyHalfTransmissionJets_discriminant (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (k : Fin 3) (out : HalfTransmissionJetCertificate)
    (h : certifyHalfTransmissionJets ax ay eta view a b j0 j1 k=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    0<1-(value eta:ℝ)^2*(1-(dot view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v))^2) := by
  have hs := certifyHalfTransmissionJets_sources ax ay eta view a b j0 j1 k out h
  have hd := certifyHalfExpressionJets_value ax ay view a b j0 j1 _ out.discriminant hs.1 u v hu hv
  rw [inlineHalfTransmissionExpr_real] at hd
  have he : outgoingDiscriminantExpr.real (halfTransmissionRealEnv
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view eta)=
      1-(value eta:ℝ)^2*(1-(dot view.realVector
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v))^2) := by
    simp [outgoingDiscriminantExpr,outgoingSinSquaredExpr,Expr.real,exprSquare,exprOne_real,halfTransmissionRealEnv,pow_two]
  rw [he] at hd
  exact (by exact_mod_cast hs.2.1 : (0:ℝ)<(value out.discriminant.azimuth.box.value.lower:ℝ)).trans_le hd.2.1

theorem certifyHalfTransmissionJets_second (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (k : Fin 3) (out : HalfTransmissionJetCertificate)
    (h : certifyHalfTransmissionJets ax ay eta view a b j0 j1 k=some out)
    (u v : ℝ) (hu : (a:ℝ)<u ∧ u<(b:ℝ)) (hv : (j0:ℝ)/16777216<v ∧ v<(j1:ℝ)/16777216) :
    out.component.azimuth.box.second.Contains (iteratedDeriv 2 (fun t => normalizedReal
      (transmitted (value eta) view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector t v)) k) u) ∧
    out.component.height.box.second.Contains (iteratedDeriv 2 (fun t => normalizedReal
      (transmitted (value eta) view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u t)) k) v) := by
  have hs := certifyHalfTransmissionJets_sources ax ay eta view a b j0 j1 k out h
  have hd := certifyHalfExpressionJets_second ax ay view a b j0 j1 _ out.component hs.2.2 u v hu hv
  have heu : (fun t => (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr k)).real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector t v) view)) =ᶠ[nhds u]
      (fun t => normalizedReal (transmitted (value eta) view.realVector
        (anisotropicCapHalf (value ax) (value ay) view.realVector t v)) k) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact inlineNormalizedTransmission_real eta _ view k
      (certifyHalfTransmissionJets_discriminant ax ay eta view a b j0 j1 k out h t v ⟨ht.1.le,ht.2.le⟩ ⟨hv.1.le,hv.2.le⟩).le
  have hev : (fun t => (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr k)).real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u t) view)) =ᶠ[nhds v]
      (fun t => normalizedReal (transmitted (value eta) view.realVector
        (anisotropicCapHalf (value ax) (value ay) view.realVector u t)) k) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact inlineNormalizedTransmission_real eta _ view k
      (certifyHalfTransmissionJets_discriminant ax ay eta view a b j0 j1 k out h u t ⟨hu.1.le,hu.2.le⟩ ⟨ht.1.le,ht.2.le⟩).le
  rw [heu.iteratedDeriv_eq 2] at hd
  rw [hev.iteratedDeriv_eq 2] at hd
  exact hd

end MtlxSpec.Certified
