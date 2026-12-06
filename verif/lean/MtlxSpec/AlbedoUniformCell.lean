import MtlxSpec.AlbedoUniformResponse
import MtlxSpec.AlbedoPreparedLeaf
import MtlxSpec.IdealAzimuthTrig

namespace MtlxSpec.Certified
open Binary32 MeasureTheory MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Parameter slots are mu, alpha and eta; each may have nonzero width. -/
abbrev AlbedoParameterBox := Fin 3 → Enclosure

def albedoCellBox (params : AlbedoParameterBox) (trig : IdealSmallTrigCertificate)
    (v : Enclosure) (i : Nat) : Enclosure :=
  match i with
  | 0 => params 0
  | 1 => params 1
  | 3 => v
  | 4 => trig.cosine
  | 5 => trig.sine
  | _ => params 2

noncomputable def albedoCellEnv (mu alpha eta u v : ℝ) (i : Nat) : ℝ :=
  match i with
  | 0 => mu
  | 1 => alpha
  | 3 => v
  | 4 => Real.cos (2*Real.pi*u)
  | 5 => Real.sin (2*Real.pi*u)
  | _ => eta

/-- Ideal physical joint response for a uniform material cell and the cap map.
This definition includes outgoing geometry, rather than thirteen independent
unproved input-box containment assumptions. -/
noncomputable def uniformAlbedoResponse (mu alpha eta u v : ℝ) : ℝ :=
  preparedPhysicalAlbedoResponse
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha eta u v) u))

theorem uniformAlbedoResponse_measurable (mu alpha eta : ℝ) :
    Measurable (fun p : ℝ × ℝ => uniformAlbedoResponse mu alpha eta p.1 p.2) := by
  unfold uniformAlbedoResponse
  simp_rw [← albedoPreparedJointExpr_real]
  apply Expr.measurableParametric
  intro n
  have hh := idealHalf_measurable alpha alpha (albedoView mu)
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals first
    | exact measurable_const
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 0
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 1
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 2

/-- Both phase coordinates and the height are enclosed by proved producers;
all remaining geometry/response operations use the checked expression evaluator. -/
def certifyUniformAlbedoRange (params : AlbedoParameterBox) (a b c d : Rat) : Option Enclosure := do
  if a ≤ b ∧ c ≤ d then
    let trig ← certifyIdealAzimuthTrig a b
    let v ← rationalRealBand ((c+d)/2) ((d-c)/2)
    certifyAlbedoResponse (albedoCellBox params trig v)
  else none

theorem certifyUniformAlbedoRange_sound (params : AlbedoParameterBox) (a b c d : Rat)
    (out : Enclosure) (h : certifyUniformAlbedoRange params a b c d = some out)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu)
    (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    out.Contains (uniformAlbedoResponse mu alpha eta u v) := by
  unfold certifyUniformAlbedoRange at h
  split_ifs at h with hd
  obtain ⟨trig,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vb,hvb,h⟩ := bindSome_exists _ _ _ h
  have htrig := certifyIdealAzimuthTrig_sound a b trig ht u hu
  have hdelta : |v-(((c+d)/2:Rat):ℝ)| ≤ (((d-c)/2:Rat):ℝ) := by
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [hv.1,hv.2]
  have hheight := rationalRealBand_sound _ _ vb hvb v hdelta
  have henv : ∀ n, (albedoCellBox params trig vb n).Contains
      (albedoCellEnv mu alpha eta u v n) := by
    intro n
    rcases n with _ | _ | _ | _ | _ | _ | n
    all_goals first | exact hm | exact ha | exact he | exact hheight | exact htrig.1 | exact htrig.2
  exact certifyAlbedoResponse_sound _ out h _ henv u rfl rfl

/-- Rejected geometry/critical-angle boxes remain rejected leaves. Numerical
witness endpoints are never substituted for a missing checked range. -/
def uniformAlbedoLeaf (params : AlbedoParameterBox) (a b c d : Rat) : Option UvPartitionBounds := do
  let out ← certifyUniformAlbedoRange params a b c d
  let r : IntegralBounds := ⟨value out.lower,value out.upper⟩
  some ⟨r,rectangleRangeIntegral r a b c d⟩

theorem uniformAlbedoLeaf_sound (params : AlbedoParameterBox) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : uniformAlbedoLeaf params a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold uniformAlbedoLeaf at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hdomain : a ≤ b ∧ c ≤ d := by
    unfold certifyUniformAlbedoRange at hr
    split_ifs at hr with hd
    · exact hd
  have hp : RectangleRangeContains
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d
      ⟨value r.lower,value r.upper⟩ := by
    intro u hu v hv
    exact (certifyUniformAlbedoRange_sound params a b c d r hr mu alpha eta u v hm ha he hu hv).2
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta) a b c d
    (value r.lower) (value r.upper) (by exact_mod_cast hdomain.1) (by exact_mod_cast hdomain.2) hp
  have hb := uvRectangleIntegral_bounds (uniformAlbedoResponse mu alpha eta) a b c d
    (value r.lower) (value r.upper) (by exact_mod_cast hdomain.1) (by exact_mod_cast hdomain.2)
    hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

/-- Acceptance proves the unit-square integral bound for every material in the
parameter box. A transport identity to the installed-table oracle is still needed. -/
def checkUniformAlbedoIntegral (params : AlbedoParameterBox) (tree : UvPartition) (upper : Rat) : Bool :=
  checkAlbedoIntegral (uniformAlbedoLeaf params) tree upper

theorem checkUniformAlbedoIntegral_sound (params : AlbedoParameterBox) (tree : UvPartition) (upper : Rat)
    (h : checkUniformAlbedoIntegral params tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu)
    (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :
    uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) 0 1 0 1 ≤ (upper : ℝ) := by
  exact checkAlbedoIntegral_sound (uniformAlbedoLeaf params)
    (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
    (uniformAlbedoResponse_measurable mu alpha eta)
    (fun a b c d r hr => uniformAlbedoLeaf_sound params mu alpha eta hm ha he a b c d r hr)
    tree upper _ rfl h

end MtlxSpec.Certified
