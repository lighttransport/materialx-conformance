import MtlxSpec.EnergyAnisotropic
import MtlxSpec.GgxNormalPower
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Microfacet reflection and Snell transport geometry
SPEC: MaterialX.PBRSpec.md L284-347, L572-590
eta denotes incident/transmitted IOR. These are real geometric and differential
identities; finite native evaluation and the global angular change of variables
remain separate obligations. eta=1 is a degenerate transmission map, not a
regular refraction-Jacobian case.
-/
namespace MtlxSpec.Transport
open Real
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Vec := Fin 3 → ℝ

def dot (v w : Vec) : ℝ := v 0*w 0+v 1*w 1+v 2*w 2

theorem dot_comm (v w : Vec) : dot v w=dot w v := by unfold dot; ring

theorem dot_linear (v h : Vec) (a b : ℝ) :
    dot (fun i => a*h i+b*v i) (fun i => a*h i+b*v i)=
      a^2*dot h h+2*a*b*dot v h+b^2*dot v v := by unfold dot; ring

def reflected (v h : Vec) : Vec := fun i => 2*dot v h*h i-v i

noncomputable def snellRoot (eta c : ℝ) : ℝ := sqrt (1-eta^2*(1-c^2))
noncomputable def snellScale (eta c : ℝ) : ℝ := eta*c-snellRoot eta c
noncomputable def transmitted (eta : ℝ) (v h : Vec) : Vec :=
  fun i => snellScale eta (dot v h)*h i-eta*v i

theorem reflected_unit (v h : Vec) (hv : dot v v=1) (hh : dot h h=1) :
    dot (reflected v h) (reflected v h)=1 := by
  have heq : reflected v h=fun i => (2*dot v h)*h i+(-1)*v i := by
    funext i; simp only [reflected]; ring
  rw [heq,dot_linear,hv,hh]
  ring

theorem reflected_half_dot (v h : Vec) (hh : dot h h=1) :
    dot (reflected v h) h=dot v h := by
  have hl : dot (reflected v h) h=2*dot v h*dot h h-dot v h := by
    simp only [reflected,dot]; ring
  rw [hl,hh]; ring

theorem snellRoot_sq (eta c : ℝ) (hg : 0 ≤ 1-eta^2*(1-c^2)) :
    (snellRoot eta c)^2=1-eta^2*(1-c^2) := Real.sq_sqrt hg

theorem transmitted_unit (eta : ℝ) (v h : Vec) (hv : dot v v=1) (hh : dot h h=1)
    (hg : 0 ≤ 1-eta^2*(1-(dot v h)^2)) :
    dot (transmitted eta v h) (transmitted eta v h)=1 := by
  have hl := dot_linear v h (snellScale eta (dot v h)) (-eta)
  change dot (fun i => snellScale eta (dot v h)*h i-eta*v i)
    (fun i => snellScale eta (dot v h)*h i-eta*v i)=1
  simp only [neg_mul,sub_eq_add_neg] at hl ⊢
  rw [hl,hv,hh]
  unfold snellScale
  nlinarith [snellRoot_sq eta (dot v h) hg]

theorem transmitted_half_dot (eta : ℝ) (v h : Vec) (hh : dot h h=1) :
    dot (transmitted eta v h) h= -snellRoot eta (dot v h) := by
  have hl : dot (transmitted eta v h) h=snellScale eta (dot v h)*dot h h-eta*dot v h := by
    simp only [transmitted,dot]; ring
  rw [hl,hh]; unfold snellScale; ring

noncomputable def refractedHalfRaw (eta : ℝ) (v h : Vec) : Vec :=
  fun i => v i+transmitted eta v h i/eta

theorem refractedHalfRaw_eq (eta : ℝ) (v h : Vec) (he : eta ≠ 0) :
    refractedHalfRaw eta v h=fun i => (dot v h-snellRoot eta (dot v h)/eta)*h i := by
  funext i
  unfold refractedHalfRaw transmitted snellScale
  field_simp [he]
  ring

theorem refractedHalfRaw_sq (eta : ℝ) (v h : Vec) (he : eta ≠ 0) (hh : dot h h=1) :
    dot (refractedHalfRaw eta v h) (refractedHalfRaw eta v h)=
      (dot v h-snellRoot eta (dot v h)/eta)^2 := by
  rw [refractedHalfRaw_eq eta v h he]
  have hl := dot_linear v h (dot v h-snellRoot eta (dot v h)/eta) 0
  simpa [hh] using hl

theorem snellScale_ne_zero (eta c : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hg : 0 ≤ 1-eta^2*(1-c^2)) : snellScale eta c ≠ 0 := by
  intro hz
  have hs := snellRoot_sq eta c hg
  have heq : eta*c=snellRoot eta c := sub_eq_zero.mp hz
  rw [← heq] at hs
  have hη : eta^2=1 := by nlinarith
  have : eta=1 := by nlinarith
  exact he1 this

/-- Native `-ih/(eta*eta*h2)`, with `hraw=v+wi/eta`. -/
noncomputable def nativeRefractionJacobian (eta : ℝ) (v h : Vec) : ℝ :=
  -dot (transmitted eta v h) h /
    (eta^2*dot (refractedHalfRaw eta v h) (refractedHalfRaw eta v h))

theorem nativeRefractionJacobian_eq (eta : ℝ) (v h : Vec) (he : eta ≠ 0) (hh : dot h h=1) :
    nativeRefractionJacobian eta v h=snellRoot eta (dot v h)/(snellScale eta (dot v h))^2 := by
  rw [nativeRefractionJacobian,transmitted_half_dot eta v h hh,refractedHalfRaw_sq eta v h he hh]
  congr 1
  · ring
  · unfold snellScale; field_simp [he]

theorem snellRoot_hasDerivAt (eta c : ℝ) (hg : 0 < 1-eta^2*(1-c^2)) :
    HasDerivAt (snellRoot eta) (eta^2*c/snellRoot eta c) c := by
  have hfun : (fun x : ℝ => 1-eta^2*(1-x^2))=(fun x => eta^2*x^2+(1-eta^2)) := by
    funext x; ring
  have hd : HasDerivAt (fun x : ℝ => 1-eta^2*(1-x^2)) (2*eta^2*c) c := by
    rw [hfun]
    convert (((hasDerivAt_id c).pow 2).const_mul (eta^2)).add_const (1-eta^2) using 1 <;>
      first | rfl | simp [id_eq]; ring
  have hs : snellRoot eta c ≠ 0 := (sqrt_pos.mpr hg).ne'
  convert hd.sqrt hg.ne' using 1
  · rfl
  · unfold snellRoot
    field_simp

theorem snellScale_hasDerivAt (eta c : ℝ) (hg : 0 < 1-eta^2*(1-c^2)) :
    HasDerivAt (snellScale eta) (-eta*snellScale eta c/snellRoot eta c) c := by
  have h := ((hasDerivAt_id c).const_mul eta).sub (snellRoot_hasDerivAt eta c hg)
  have hs : snellRoot eta c ≠ 0 := (sqrt_pos.mpr hg).ne'
  convert h using 1
  · rfl
  · unfold snellScale
    field_simp [hs]
    <;> ring

theorem normalSnellCos_hasDerivAt (eta c : ℝ) (hg : 0 < 1-eta^2*(1-c^2)) :
    HasDerivAt (normalSnellCos eta) ((snellScale eta c)^2/snellRoot eta c) c := by
  have hr := snellRoot_hasDerivAt eta c hg
  have h := ((hasDerivAt_const c eta).sub (((hasDerivAt_id c).pow 2).const_mul eta)).add
    ((hasDerivAt_id c).mul hr)
  have hs : snellRoot eta c ≠ 0 := (sqrt_pos.mpr hg).ne'
  convert h using 1
  · funext x; simp only [normalSnellCos,snellRoot,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq]; ring
  · simp only [id_eq,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,one_mul,zero_sub]
    unfold snellScale
    field_simp [hs]
    <;> ring

theorem normalSnellCos_deriv_pos (eta c : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hg : 0 < 1-eta^2*(1-c^2)) :
    0 < (snellScale eta c)^2/snellRoot eta c := by
  exact div_pos (sq_pos_of_ne_zero (snellScale_ne_zero eta c he he1 hg.le)) (sqrt_pos.mpr hg)

/-- The native refraction factor is the reciprocal of the normal-view
solid-angle cosine derivative, rather than an assumed normalizer. -/
theorem nativeJacobian_normal_derivative (eta : ℝ) (v h : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hh : dot h h=1)
    (hg : 0 < 1-eta^2*(1-(dot v h)^2)) :
    nativeRefractionJacobian eta v h * ((snellScale eta (dot v h))^2/snellRoot eta (dot v h))=1 := by
  rw [nativeRefractionJacobian_eq eta v h he.ne' hh]
  have hk := snellScale_ne_zero eta (dot v h) he he1 hg.le
  have hs : snellRoot eta (dot v h) ≠ 0 := (sqrt_pos.mpr hg).ne'
  field_simp

/-- Differential columns in an orthonormal half-vector frame with view
coordinates (a,0,c). snellScale_hasDerivAt supplies the scale derivative. -/
noncomputable def snellTangentX (eta c a : ℝ) : Vec :=
  ![snellScale eta c,0,-eta*snellScale eta c*a/snellRoot eta c]
noncomputable def snellTangentY (eta c : ℝ) : Vec := ![0,snellScale eta c,0]

def tangentGram (x y : Vec) : ℝ := dot x x*dot y y-(dot x y)^2

theorem snellTangentGram_eq (eta c a : ℝ) (hu : a^2+c^2=1)
    (hg : 0 < 1-eta^2*(1-c^2)) :
    tangentGram (snellTangentX eta c a) (snellTangentY eta c)=
      ((snellScale eta c)^2/snellRoot eta c)^2 := by
  have hs : snellRoot eta c ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hnorm : (snellRoot eta c)^2+eta^2*a^2=1 := by
    rw [snellRoot_sq eta c hg.le]; nlinarith [hu]
  simp [tangentGram,snellTangentX,snellTangentY,dot]
  field_simp [hs]
  linear_combination (snellScale eta c)^4*hnorm

theorem snellTangentArea_eq (eta c a : ℝ) (hu : a^2+c^2=1)
    (hg : 0 < 1-eta^2*(1-c^2)) :
    sqrt (tangentGram (snellTangentX eta c a) (snellTangentY eta c))=
      (snellScale eta c)^2/snellRoot eta c := by
  rw [snellTangentGram_eq eta c a hu hg,Real.sqrt_sq]
  exact div_nonneg (sq_nonneg _) (sqrt_nonneg _)

noncomputable def halfChartX (x : ℝ) : Vec := ![x,0,sqrt (1-x^2)]
noncomputable def halfChartY (y : ℝ) : Vec := ![0,y,sqrt (1-y^2)]

private theorem chartRoot_deriv : HasDerivAt (fun x : ℝ => sqrt (1-x^2)) 0 0 := by
  have h := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).pow 2)).sqrt (by norm_num)
  simpa using h

private theorem halfChartX_deriv : HasDerivAt halfChartX ![1,0,0] 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert hasDerivAt_id (0:ℝ) using 1 <;> rfl
  · simpa [halfChartX] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simpa [halfChartX] using chartRoot_deriv

private theorem halfChartY_deriv : HasDerivAt halfChartY ![0,1,0] 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [halfChartY] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · convert hasDerivAt_id (0:ℝ) using 1 <;> rfl
  · simpa [halfChartY] using chartRoot_deriv

theorem transmitted_chartX_deriv (eta c a : ℝ) (hg : 0 < 1-eta^2*(1-c^2)) :
    HasDerivAt (fun x => transmitted eta ![a,0,c] (halfChartX x)) (snellTangentX eta c a) 0 := by
  have hd : HasDerivAt (fun x => dot ![a,0,c] (halfChartX x)) a 0 := by
    convert ((hasDerivAt_id (0:ℝ)).const_mul a).add (chartRoot_deriv.const_mul c) using 1 <;> simp [dot,halfChartX] <;> rfl
  have ho : HasDerivAt (snellScale eta) (-eta*snellScale eta c/snellRoot eta c)
      (dot ![a,0,c] (halfChartX 0)) := by
    simpa [dot,halfChartX] using snellScale_hasDerivAt eta c hg
  have hk := ho.comp 0 hd
  have ht := (hk.smul halfChartX_deriv).sub_const (fun i : Fin 3 => eta*(![a,0,c] : Vec) i)
  convert ht using 1
  · rfl
  · funext i
    fin_cases i <;> simp [snellTangentX,halfChartX,dot] <;> ring

theorem transmitted_chartY_deriv (eta c a : ℝ) (hg : 0 < 1-eta^2*(1-c^2)) :
    HasDerivAt (fun y => transmitted eta ![a,0,c] (halfChartY y)) (snellTangentY eta c) 0 := by
  have hd : HasDerivAt (fun y => dot ![a,0,c] (halfChartY y)) 0 0 := by
    simpa [dot,halfChartY] using chartRoot_deriv.const_mul c
  have ho : HasDerivAt (snellScale eta) (-eta*snellScale eta c/snellRoot eta c)
      (dot ![a,0,c] (halfChartY 0)) := by
    simpa [dot,halfChartY] using snellScale_hasDerivAt eta c hg
  have hk := ho.comp 0 hd
  have ht := (hk.smul halfChartY_deriv).sub_const (fun i : Fin 3 => eta*(![a,0,c] : Vec) i)
  convert ht using 1
  · rfl
  · funext i
    fin_cases i <;> simp [snellTangentY,halfChartY,dot]

def reflectionTangentX (c a : ℝ) : Vec := ![2*c,0,2*a]
def reflectionTangentY (c : ℝ) : Vec := ![0,2*c,0]

theorem reflected_chartX_deriv (c a : ℝ) :
    HasDerivAt (fun x => reflected ![a,0,c] (halfChartX x)) (reflectionTangentX c a) 0 := by
  have hd : HasDerivAt (fun x => dot ![a,0,c] (halfChartX x)) a 0 := by
    convert ((hasDerivAt_id (0:ℝ)).const_mul a).add (chartRoot_deriv.const_mul c) using 1 <;>
      simp [dot,halfChartX] <;> rfl
  have ht := ((hd.const_mul 2).smul halfChartX_deriv).sub_const (![a,0,c] : Vec)
  convert ht using 1
  · rfl
  · funext i; fin_cases i <;> simp [reflectionTangentX,halfChartX,dot]

theorem reflected_chartY_deriv (c a : ℝ) :
    HasDerivAt (fun y => reflected ![a,0,c] (halfChartY y)) (reflectionTangentY c) 0 := by
  have hd : HasDerivAt (fun y => dot ![a,0,c] (halfChartY y)) 0 0 := by
    simpa [dot,halfChartY] using chartRoot_deriv.const_mul c
  have ht := ((hd.const_mul 2).smul halfChartY_deriv).sub_const (![a,0,c] : Vec)
  convert ht using 1
  · rfl
  · funext i; fin_cases i <;> simp [reflectionTangentY,halfChartY,dot]

theorem reflectionTangentGram_eq (c a : ℝ) (hu : a^2+c^2=1) :
    tangentGram (reflectionTangentX c a) (reflectionTangentY c)=(4*c)^2 := by
  simp [tangentGram,reflectionTangentX,reflectionTangentY,dot]
  linear_combination 16*c^2*hu

theorem reflectionTangentArea_eq (c a : ℝ) (hu : a^2+c^2=1) (hc : 0 ≤ c) :
    sqrt (tangentGram (reflectionTangentX c a) (reflectionTangentY c))=4*c := by
  rw [reflectionTangentGram_eq c a hu,Real.sqrt_sq (by positivity : 0 ≤ 4*c)]

theorem nativeRefractionJacobian_area (eta c a : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hu : a^2+c^2=1) (hg : 0 < 1-eta^2*(1-c^2)) :
    nativeRefractionJacobian eta ![a,0,c] ![0,0,1]=
      1/sqrt (tangentGram (snellTangentX eta c a) (snellTangentY eta c)) := by
  rw [nativeRefractionJacobian_eq eta _ _ he.ne' (by simp [dot]),snellTangentArea_eq eta c a hu hg]
  simp only [dot,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num

/-- Explicit native power convention. Radiance transport in the same
incident/transmitted-IOR coordinates scales the transmitted branch by eta².
The unit power budget below applies to the power convention. -/
inductive Convention where
  | power
  | radiance
  deriving DecidableEq, Repr

def transmissionScale (mode : Convention) (eta : ℝ) : ℝ :=
  match mode with | .power => 1 | .radiance => eta^2

theorem power_joint_budget (f mr mt : ℝ) (hf : 0 ≤ f ∧ f ≤ 1)
    (hr : 0 ≤ mr ∧ mr ≤ 1) (ht : 0 ≤ mt ∧ mt ≤ 1) :
    0 ≤ f*mr+(1-f)*mt ∧ f*mr+(1-f)*mt ≤ 1 := by
  have h := dielectric_fraction_budget f mr mt hf hr ht
  exact ⟨add_nonneg h.1 h.2.1,h.2.2⟩

theorem radiance_to_power (eta f mr mt : ℝ) (he : eta ≠ 0) :
    f*mr+((transmissionScale .radiance eta)*(1-f)*mt)/(eta^2)=f*mr+(1-f)*mt := by
  simp only [transmissionScale]
  field_simp

theorem tir_fresnel (eta c : ℝ) (htir : 1-eta^2*(1-c^2) ≤ 0) :
    nativeDielectricPowerFresnel eta c=1 := by
  simp [nativeDielectricPowerFresnel,htir]

theorem tir_transmitted_power_zero (eta c mask : ℝ) (htir : 1-eta^2*(1-c^2) ≤ 0) :
    (1-nativeDielectricPowerFresnel eta c)*mask=0 := by rw [tir_fresnel eta c htir]; ring

/-- Real uncoated BRDF from D, F and correlated G2, with positive view/light
normal cosines. Multiplying by the derived reflection area recovers proposal
power D*G1*c/nv times Fresnel and G2/G1. -/
noncomputable def reflectionKernel (d f g2 nv nl : ℝ) : ℝ := d*f*g2/(4*nv*nl)

theorem reflectionKernel_pullback (d f g1 g2 nv nl c : ℝ)
    (hv : nv ≠ 0) (hl : nl ≠ 0) (hg : g1 ≠ 0) :
    reflectionKernel d f g2 nv nl * nl * (4*c) = (d*g1*c/nv)*f*(g2/g1) := by
  unfold reflectionKernel
  field_simp

/-- Native power-form transmission kernel, before tint and layer attenuation. -/
noncomputable def transmissionKernel (density fresnel mask jacobian nl : ℝ) : ℝ :=
  mask*(1-fresnel)*density*jacobian/nl

theorem transmissionKernel_pullback (density fresnel mask jacobian nl area : ℝ)
    (hl : nl ≠ 0) (harea : jacobian*area=1) :
    transmissionKernel density fresnel mask jacobian nl * nl * area=
      density*(1-fresnel)*mask := by
  unfold transmissionKernel
  calc _ = density*(1-fresnel)*mask*(jacobian*area) := by field_simp
       _ = _ := by rw [harea]; ring

theorem snellTangentArea_pos (eta c a : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hu : a^2+c^2=1) (hg : 0 < 1-eta^2*(1-c^2)) :
    0 < sqrt (tangentGram (snellTangentX eta c a) (snellTangentY eta c)) := by
  rw [snellTangentArea_eq eta c a hu hg]
  exact normalSnellCos_deriv_pos eta c he he1 hg

theorem radiance_budget_requires_conversion :
    (0:ℝ)*1+transmissionScale .radiance 2*(1-0)*1=4 := by norm_num [transmissionScale]

theorem halfChartX_unit (x : ℝ) (hx : x^2 ≤ 1) : dot (halfChartX x) (halfChartX x)=1 := by
  have hs := sq_sqrt (by linarith : 0 ≤ 1-x^2)
  simp [halfChartX,dot]
  nlinarith [hs]

theorem halfChartY_unit (y : ℝ) (hy : y^2 ≤ 1) : dot (halfChartY y) (halfChartY y)=1 := by
  have hs := sq_sqrt (by linarith : 0 ≤ 1-y^2)
  simp [halfChartY,dot]
  nlinarith [hs]

theorem halfChart_tangent_area : sqrt (tangentGram ![1,0,0] ![0,1,0])=1 := by
  norm_num [tangentGram,dot]

end MtlxSpec.Transport
