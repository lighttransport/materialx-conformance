import MtlxSpec.MicrofacetTransport

/-!
# Real spherical-cap VNDF construction
SPEC: MaterialX.PBRSpec.md L319-350
This is the ideal real reference for sample_conductor_vndf, with exact pi and
real trig/sqrt. Native rounded constants, binary32/libm/compiler behavior and
global measure change of variables require separate transfer proofs.
-/
namespace MtlxSpec.Transport
open Real MeasureTheory
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

noncomputable def capRaw (view cap : Vec) : Vec := fun i => cap i+view i
noncomputable def capHalf (view cap : Vec) : Vec :=
  fun i => capRaw view cap i / sqrt (dot (capRaw view cap) (capRaw view cap))

def capDomain (view cap : Vec) : Prop := dot cap cap=1 ∧ -view 2<cap 2
def visibleHalfDomain (view half : Vec) : Prop := dot half half=1 ∧ 0<half 2 ∧ 0<dot view half

theorem capRaw_norm (view cap : Vec) (hv : dot view view=1) (hc : dot cap cap=1) :
    dot (capRaw view cap) (capRaw view cap)=2*(1+dot view cap) := by
  have he : dot (capRaw view cap) (capRaw view cap)=dot cap cap+2*dot view cap+dot view view := by
    unfold capRaw dot;ring
  rw [he,hv,hc];ring

theorem capRaw_norm_pos (view cap : Vec) (hz : -view 2<cap 2) :
    0<dot (capRaw view cap) (capRaw view cap) := by
  have hpos : 0<cap 2+view 2 := by linarith
  unfold dot capRaw
  nlinarith [sq_nonneg (cap 0+view 0),sq_nonneg (cap 1+view 1),sq_pos_of_pos hpos]

theorem capHalf_unit (view cap : Vec) (hz : -view 2<cap 2) :
    dot (capHalf view cap) (capHalf view cap)=1 := by
  have hq := capRaw_norm_pos view cap hz
  calc
    _ = dot (capRaw view cap) (capRaw view cap)/(sqrt (dot (capRaw view cap) (capRaw view cap)))^2 := by
      unfold capHalf dot;ring
    _ = 1 := by rw [Real.sq_sqrt hq.le];exact div_self hq.ne'

theorem capHalf_z_pos (view cap : Vec) (hz : -view 2<cap 2) : 0<capHalf view cap 2 := by
  exact div_pos (by dsimp [capRaw];linarith) (Real.sqrt_pos.mpr (capRaw_norm_pos view cap hz))

theorem capHalf_view_dot (view cap : Vec) (hv : dot view view=1) (hc : dot cap cap=1)
    (hz : -view 2<cap 2) :
    dot view (capHalf view cap)=sqrt (dot (capRaw view cap) (capRaw view cap))/2 := by
  let q := dot (capRaw view cap) (capRaw view cap)
  let l := sqrt q
  have hl : 0<l := Real.sqrt_pos.mpr (capRaw_norm_pos view cap hz)
  have hsq : l^2=q := Real.sq_sqrt (capRaw_norm_pos view cap hz).le
  have hq : q=2*(1+dot view cap) := capRaw_norm view cap hv hc
  have he : dot view (capHalf view cap)=(dot view cap+dot view view)/l := by
    change view 0*((cap 0+view 0)/l)+view 1*((cap 1+view 1)/l)+view 2*((cap 2+view 2)/l)=
      (view 0*cap 0+view 1*cap 1+view 2*cap 2+(view 0*view 0+view 1*view 1+view 2*view 2))/l
    ring
  rw [he,hv]
  change (dot view cap+1)/l=l/2
  field_simp
  nlinarith

theorem capHalf_mem_visible (view cap : Vec) (hv : dot view view=1) (hc : capDomain view cap) :
    visibleHalfDomain view (capHalf view cap) := by
  refine ⟨capHalf_unit view cap hc.2,capHalf_z_pos view cap hc.2,?_⟩
  rw [capHalf_view_dot view cap hv hc.1 hc.2]
  exact div_pos (Real.sqrt_pos.mpr (capRaw_norm_pos view cap hc.2)) (by norm_num)

theorem capHalf_reflection_inverse (view cap : Vec) (hv : dot view view=1) (hc : capDomain view cap) :
    reflected view (capHalf view cap)=cap := by
  have hdot := capHalf_view_dot view cap hv hc.1 hc.2
  have hl := (Real.sqrt_pos.mpr (capRaw_norm_pos view cap hc.2)).ne'
  funext i
  simp only [reflected,hdot,capHalf,capRaw]
  field_simp
  ring

theorem reflected_mem_cap (view half : Vec) (hv : dot view view=1) (hh : visibleHalfDomain view half) :
    capDomain view (reflected view half) := by
  refine ⟨reflected_unit view half hv hh.1,?_⟩
  unfold reflected
  nlinarith [mul_pos hh.2.1 hh.2.2]

theorem reflected_capHalf_inverse (view half : Vec) (hh : visibleHalfDomain view half) :
    capHalf view (reflected view half)=half := by
  let c := dot view half
  have hc : 0<c := hh.2.2
  have hraw : capRaw view (reflected view half)=fun i => 2*c*half i := by
    funext i;dsimp [capRaw,reflected,c];ring
  have hq : dot (capRaw view (reflected view half)) (capRaw view (reflected view half))=(2*c)^2 := by
    rw [hraw]
    calc
      _ = (2*c)^2*dot half half := by unfold dot;ring
      _ = _ := by rw [hh.1];ring
  funext i
  unfold capHalf
  rw [hq,Real.sqrt_sq (by positivity : 0≤2*c),hraw]
  dsimp
  field_simp

theorem capHalf_bijOn (view : Vec) (hv : dot view view=1) :
    Set.BijOn (capHalf view) {cap | capDomain view cap} {half | visibleHalfDomain view half} := by
  refine ⟨?_,?_,?_⟩
  · intro cap hc;exact capHalf_mem_visible view cap hv hc
  · intro c hc d hd he
    calc
      c = reflected view (capHalf view c) := (capHalf_reflection_inverse view c hv hc).symm
      _ = reflected view (capHalf view d) := by rw [he]
      _ = d := capHalf_reflection_inverse view d hv hd
  · intro half hh
    exact ⟨reflected view half,reflected_mem_cap view half hv hh,reflected_capHalf_inverse view half hh⟩

noncomputable def capZ (vz u : ℝ) : ℝ := (1-u)*(1+vz)-vz
noncomputable def capPoint (phi z : ℝ) : Vec :=
  ![sqrt (1-z^2)*cos phi,sqrt (1-z^2)*sin phi,z]
noncomputable def capSample (view : Vec) (u v : ℝ) : Vec := capPoint (2*π*u) (capZ (view 2) v)

theorem capZ_eq (vz u : ℝ) : capZ vz u=1-(1+vz)*u := by unfold capZ;ring

theorem view_z_le_one (view : Vec) (hv : dot view view=1) : view 2≤1 := by
  unfold dot at hv
  nlinarith [sq_nonneg (view 0),sq_nonneg (view 1)]

theorem capZ_bounds (vz u : ℝ) (hz : 0<vz) (hz1 : vz≤1) (hu : 0≤u) (hu1 : u<1) :
    -vz<capZ vz u ∧ capZ vz u≤1 ∧ -1≤capZ vz u := by
  have hp : 0<(1-u)*(1+vz) := mul_pos (by linarith) (by linarith)
  have hn : 0≤(1+vz)*u := mul_nonneg (by linarith) hu
  rw [capZ_eq]
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem capPoint_unit (phi z : ℝ) (hz : -1≤z) (hz1 : z≤1) : dot (capPoint phi z) (capPoint phi z)=1 := by
  have hq : 0≤1-z^2 := by nlinarith
  have hs := Real.sq_sqrt hq
  have ht := Real.cos_sq_add_sin_sq phi
  calc
    _ = (sqrt (1-z^2))^2*((cos phi)^2+(sin phi)^2)+z^2 := by
      change (sqrt (1-z^2)*cos phi)*(sqrt (1-z^2)*cos phi)+
        (sqrt (1-z^2)*sin phi)*(sqrt (1-z^2)*sin phi)+z*z=_
      ring
    _ = 1 := by rw [ht,hs];ring

theorem capSample_mem (view : Vec) (hv : dot view view=1) (hvz : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) : capDomain view (capSample view u v) := by
  have hz := capZ_bounds (view 2) v hvz (view_z_le_one view hv) hv0 hv1
  exact ⟨capPoint_unit _ _ hz.2.2 hz.2.1,by simpa [capSample,capPoint] using hz.1⟩

theorem capSample_half_visible (view : Vec) (hv : dot view view=1) (hvz : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) : visibleHalfDomain view (capHalf view (capSample view u v)) :=
  capHalf_mem_visible view _ hv (capSample_mem view hv hvz u v hv0 hv1)

theorem capSample_raw_clamp_inactive (view : Vec) (hv : dot view view=1) (hvz : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v<1) :
    max (capRaw view (capSample view u v) 2) 0=capRaw view (capSample view u v) 2 := by
  have hs := (capZ_bounds (view 2) v hvz (view_z_le_one view hv) hv0 hv1).1
  apply max_eq_left
  dsimp [capRaw,capSample,capPoint]
  linarith

noncomputable def capAzimuthTangent (phi z : ℝ) : Vec :=
  ![-sqrt (1-z^2)*sin phi,sqrt (1-z^2)*cos phi,0]
noncomputable def capHeightTangent (phi z : ℝ) : Vec :=
  ![-z/sqrt (1-z^2)*cos phi,-z/sqrt (1-z^2)*sin phi,1]

theorem capPoint_phi_deriv (phi z : ℝ) :
    HasDerivAt (fun t => capPoint t z) (capAzimuthTangent phi z) phi := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [capPoint,capAzimuthTangent,mul_neg,neg_mul] using
      (Real.hasDerivAt_cos phi).const_mul (sqrt (1-z^2))
  · simpa [capPoint,capAzimuthTangent] using
      (Real.hasDerivAt_sin phi).const_mul (sqrt (1-z^2))
  · simpa [capPoint,capAzimuthTangent] using hasDerivAt_const phi z

theorem capPoint_z_deriv (phi z : ℝ) (hz : -1<z) (hz1 : z<1) :
    HasDerivAt (fun t => capPoint phi t) (capHeightTangent phi z) z := by
  have hq : 0<1-z^2 := by nlinarith
  have hr : HasDerivAt (fun t : ℝ => sqrt (1-t^2)) (-z/sqrt (1-z^2)) z := by
    have h := ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).sqrt hq.ne'
    convert h using 1 <;> simp
    ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [capPoint,capHeightTangent] using hr.mul_const (cos phi)
  · simpa [capPoint,capHeightTangent] using hr.mul_const (sin phi)
  · convert hasDerivAt_id (z:ℝ) using 1 <;> rfl

theorem capAzimuth_norm (phi z : ℝ) :
    dot (capAzimuthTangent phi z) (capAzimuthTangent phi z)=(sqrt (1-z^2))^2 := by
  calc
    _ = (sqrt (1-z^2))^2*((sin phi)^2+(cos phi)^2) := by
      change (-sqrt (1-z^2)*sin phi)*(-sqrt (1-z^2)*sin phi)+
        (sqrt (1-z^2)*cos phi)*(sqrt (1-z^2)*cos phi)+0*0=_
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq];ring

theorem capHeight_norm (phi z : ℝ) (hz : -1<z) (hz1 : z<1) :
    dot (capHeightTangent phi z) (capHeightTangent phi z)=1/(sqrt (1-z^2))^2 := by
  have hq : 0<1-z^2 := by nlinarith
  have hr : 0<sqrt (1-z^2) := Real.sqrt_pos.mpr hq
  have hs := Real.sq_sqrt hq.le
  calc
    _ = (z^2/(sqrt (1-z^2))^2)*((cos phi)^2+(sin phi)^2)+1 := by
      change (-z/sqrt (1-z^2)*cos phi)*(-z/sqrt (1-z^2)*cos phi)+
        (-z/sqrt (1-z^2)*sin phi)*(-z/sqrt (1-z^2)*sin phi)+1*1=_
      ring
    _ = _ := by
      rw [Real.cos_sq_add_sin_sq]
      field_simp
      nlinarith

theorem capTangents_orthogonal (phi z : ℝ) :
    dot (capAzimuthTangent phi z) (capHeightTangent phi z)=0 := by
  change (-sqrt (1-z^2)*sin phi)*(-z/sqrt (1-z^2)*cos phi)+
    (sqrt (1-z^2)*cos phi)*(-z/sqrt (1-z^2)*sin phi)+0*1=0
  ring

theorem capPoint_tangentGram (phi z : ℝ) (hz : -1<z) (hz1 : z<1) :
    tangentGram (capAzimuthTangent phi z) (capHeightTangent phi z)=1 := by
  have hq : 0<1-z^2 := by nlinarith
  have hr := (Real.sqrt_pos.mpr hq).ne'
  rw [tangentGram,capAzimuth_norm,capHeight_norm phi z hz hz1,capTangents_orthogonal]
  field_simp
  norm_num

theorem capPoint_area (phi z : ℝ) (hz : -1<z) (hz1 : z<1) :
    sqrt (tangentGram (capAzimuthTangent phi z) (capHeightTangent phi z))=1 := by
  rw [capPoint_tangentGram phi z hz hz1,Real.sqrt_one]

noncomputable def capUTangent (view : Vec) (u v : ℝ) : Vec :=
  fun i => (2*π)*capAzimuthTangent (2*π*u) (capZ (view 2) v) i
noncomputable def capVTangent (view : Vec) (u v : ℝ) : Vec :=
  fun i => (-(1+view 2))*capHeightTangent (2*π*u) (capZ (view 2) v) i

theorem capZ_deriv (vz v : ℝ) : HasDerivAt (capZ vz) (-(1+vz)) v := by
  have h := (hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).const_mul (1+vz))
  convert h using 1
  · funext t;rw [capZ_eq];rfl
  · simp

theorem capSample_u_deriv (view : Vec) (u v : ℝ) :
    HasDerivAt (fun t => capSample view t v) (capUTangent view u v) u := by
  have h := (capPoint_phi_deriv (2*π*u) (capZ (view 2) v)).scomp u ((hasDerivAt_id u).const_mul (2*π))
  convert h using 1
  · rfl
  · funext i;simp [capUTangent,Pi.smul_apply,smul_eq_mul]

theorem capSample_v_deriv (view : Vec) (u v : ℝ)
    (hz : -1<capZ (view 2) v) (hz1 : capZ (view 2) v<1) :
    HasDerivAt (fun t => capSample view u t) (capVTangent view u v) v := by
  have h := (capPoint_z_deriv (2*π*u) (capZ (view 2) v) hz hz1).scomp v (capZ_deriv (view 2) v)
  convert h using 1
  · rfl
  · funext i;simp [capVTangent,Pi.smul_apply,smul_eq_mul]

theorem tangentGram_scale (x y : Vec) (a b : ℝ) :
    tangentGram (fun i => a*x i) (fun i => b*y i)=a^2*b^2*tangentGram x y := by
  unfold tangentGram dot;ring

theorem capSample_tangentGram (view : Vec) (u v : ℝ)
    (hz : -1<capZ (view 2) v) (hz1 : capZ (view 2) v<1) :
    tangentGram (capUTangent view u v) (capVTangent view u v)=(2*π*(1+view 2))^2 := by
  unfold capUTangent capVTangent
  rw [tangentGram_scale,capPoint_tangentGram _ _ hz hz1]
  ring

theorem capSample_area (view : Vec) (u v : ℝ) (hv : 0<view 2)
    (hz : -1<capZ (view 2) v) (hz1 : capZ (view 2) v<1) :
    sqrt (tangentGram (capUTangent view u v) (capVTangent view u v))=2*π*(1+view 2) := by
  rw [capSample_tangentGram view u v hz hz1,Real.sqrt_sq (by positivity : 0≤2*π*(1+view 2))]

noncomputable def uniformCapDensity (view : Vec) : ℝ := 1/(2*π*(1+view 2))
noncomputable def unitVisibleHalfDensity (view half : Vec) : ℝ :=
  max 0 (dot view half)/(π*MtlxSpec.anisotropicVisibleArea 1 1 (view 0) (view 1) (view 2))

theorem uniformCapDensity_pos (view : Vec) (hv : 0<view 2) : 0<uniformCapDensity view := by
  unfold uniformCapDensity;positivity

theorem uniformCapDensity_area (view : Vec) (u v : ℝ) (hv : 0<view 2)
    (hz : -1<capZ (view 2) v) (hz1 : capZ (view 2) v<1) :
    uniformCapDensity view*sqrt (tangentGram (capUTangent view u v) (capVTangent view u v))=1 := by
  rw [capSample_area view u v hv hz hz1]
  unfold uniformCapDensity
  field_simp

theorem unitVisibleArea (view : Vec) (hv : dot view view=1) :
    MtlxSpec.anisotropicVisibleArea 1 1 (view 0) (view 1) (view 2)=(1+view 2)/2 := by
  have hs : (view 0)^2+(view 1)^2+(view 2)^2=1 := by simpa [dot,pow_two] using hv
  unfold MtlxSpec.anisotropicVisibleArea
  rw [one_mul,one_mul,hs,Real.sqrt_one]
  ring

theorem unitVisibleHalfDensity_cap_pullback (view half : Vec) (hv : dot view view=1)
    (hvz : 0<view 2) (hc : 0≤dot view half) :
    unitVisibleHalfDensity view half=uniformCapDensity view*(4*dot view half) := by
  unfold unitVisibleHalfDensity uniformCapDensity
  rw [max_eq_right hc,unitVisibleArea view hv]
  field_simp
  ring

theorem unitVisibleHalfDensity_frame_area (a c : ℝ) (hu : a^2+c^2=1) (hc : 0<c) :
    uniformCapDensity ![a,0,c]*sqrt (tangentGram (reflectionTangentX c a) (reflectionTangentY c))=
      unitVisibleHalfDensity ![a,0,c] ![0,0,1] := by
  have hv : dot (![a,0,c] : Vec) ![a,0,c]=1 := by simpa [dot,pow_two] using hu
  have hz : (0:ℝ)<(![a,0,c] : Vec) 2 := by simpa using hc
  have hdot : dot (![a,0,c] : Vec) ![0,0,1]=c := by simp [dot]
  rw [unitVisibleHalfDensity_cap_pullback _ _ hv hz (by rw [hdot];exact hc.le),reflectionTangentArea_eq c a hu hc.le,hdot]

private theorem dot_eq_dotProduct (x y : Vec) : dot x y=dotProduct x y := by
  simp [dot,dotProduct,Fin.sum_univ_succ,add_assoc]

private theorem frame_parseval (view x y h : Vec)
    (hx : dot x x=1) (hy : dot y y=1) (hh : dot h h=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) :
    (dot view x)^2+(dot view y)^2+(dot view h)^2=dot view view := by
  let m : Matrix (Fin 3) (Fin 3) ℝ := ![x,y,h]
  have hm : m*m.transpose=1 := by
    ext i j
    change dotProduct (m i) (m j)=(1:Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [← dot_eq_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [m,hx,hy,hh,hxy,hxh,hyh,dot_comm]
  have hi : m.transpose*m=1 := mul_eq_one_comm.mp hm
  have hp := Matrix.dotProduct_transpose_mulVec m view (Matrix.mulVec m view)
  rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec] at hp
  have hc : Matrix.mulVec m view=![dot view x,dot view y,dot view h] := by
    ext i
    fin_cases i <;> simp [m,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,dot] <;> ring
  rw [hc] at hp
  simpa [← dot_eq_dotProduct,dot,pow_two,add_assoc] using hp.symm

noncomputable def reflectionDifferential (view half tangent : Vec) : Vec :=
  fun i => 2*dot view tangent*half i+2*dot view half*tangent i

theorem reflectionDifferential_gram (view h x y : Vec)
    (hv : dot view view=1) (hx : dot x x=1) (hy : dot y y=1) (hh : dot h h=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) :
    tangentGram (reflectionDifferential view h x) (reflectionDifferential view h y)=(4*dot view h)^2 := by
  let a := dot view x
  let b := dot view y
  let c := dot view h
  have hp : a^2+b^2+c^2=1 := (frame_parseval view x y h hx hy hh hxy hxh hyh).trans hv
  have hxx : dot (reflectionDifferential view h x) (reflectionDifferential view h x)=4*(a^2+c^2) := by
    calc
      _ = (2*a)^2*dot h h+2*(2*a)*(2*c)*dot x h+(2*c)^2*dot x x := by dsimp only [a,c];unfold reflectionDifferential dot;ring
      _ = _ := by rw [hh,hxh,hx];ring
  have hyy : dot (reflectionDifferential view h y) (reflectionDifferential view h y)=4*(b^2+c^2) := by
    calc
      _ = (2*b)^2*dot h h+2*(2*b)*(2*c)*dot y h+(2*c)^2*dot y y := by dsimp only [b,c];unfold reflectionDifferential dot;ring
      _ = _ := by rw [hh,hyh,hy];ring
  have hcross : dot (reflectionDifferential view h x) (reflectionDifferential view h y)=4*a*b := by
    calc
      _ = 4*a*b*dot h h+4*a*c*dot y h+4*b*c*dot x h+4*c^2*dot x y := by dsimp only [a,b,c];unfold reflectionDifferential dot;ring
      _ = _ := by rw [hh,hyh,hxh,hxy];ring
  rw [tangentGram,hxx,hyy,hcross]
  change 4*(a^2+c^2)*(4*(b^2+c^2))-(4*a*b)^2=(4*c)^2
  linear_combination 16*c^2*hp

theorem reflectionDifferential_area (view h x y : Vec)
    (hv : dot view view=1) (hx : dot x x=1) (hy : dot y y=1) (hh : dot h h=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) (hc : 0≤dot view h) :
    sqrt (tangentGram (reflectionDifferential view h x) (reflectionDifferential view h y))=4*dot view h := by
  rw [reflectionDifferential_gram view h x y hv hx hy hh hxy hxh hyh,Real.sqrt_sq (by positivity : 0≤4*dot view h)]

noncomputable def sphereTangentChart (h tangent : Vec) (t : ℝ) : Vec :=
  fun i => sqrt (1-t^2)*h i+t*tangent i

theorem sphereTangentChart_zero (h tangent : Vec) : sphereTangentChart h tangent 0=h := by
  funext i;simp [sphereTangentChart]

theorem sphereTangentChart_deriv (h tangent : Vec) :
    HasDerivAt (sphereTangentChart h tangent) tangent 0 := by
  have hr : HasDerivAt (fun t : ℝ => sqrt (1-t^2)) 0 0 := by
    have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).pow 2)).sqrt (by norm_num)
    simpa using hh
  apply hasDerivAt_pi.mpr
  intro i
  have hi := (hr.mul_const (h i)).add ((hasDerivAt_id (0:ℝ)).mul_const (tangent i))
  convert hi using 1
  · rfl
  · simp

theorem sphereTangentChart_unit (h tangent : Vec) (hh : dot h h=1) (ht : dot tangent tangent=1)
    (hhT : dot h tangent=0) (t : ℝ) (hl : -1≤t) (hu : t≤1) :
    dot (sphereTangentChart h tangent t) (sphereTangentChart h tangent t)=1 := by
  have hq : 0≤1-t^2 := by nlinarith
  have he : dot (sphereTangentChart h tangent t) (sphereTangentChart h tangent t)=
      (sqrt (1-t^2))^2*dot h h+2*sqrt (1-t^2)*t*dot h tangent+t^2*dot tangent tangent := by
    unfold dot sphereTangentChart;ring
  rw [he,hh,ht,hhT,Real.sq_sqrt hq]
  ring

theorem reflected_sphereChart_deriv (view h tangent : Vec) :
    HasDerivAt (fun t => reflected view (sphereTangentChart h tangent t))
      (reflectionDifferential view h tangent) 0 := by
  have hr : HasDerivAt (fun t : ℝ => sqrt (1-t^2)) 0 0 := by
    have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).pow 2)).sqrt (by norm_num)
    simpa using hh
  have hd : HasDerivAt (fun t => dot view (sphereTangentChart h tangent t)) (dot view tangent) 0 := by
    have hh := (hr.mul_const (dot view h)).add ((hasDerivAt_id (0:ℝ)).mul_const (dot view tangent))
    convert hh using 1
    · funext t
      change dot view (sphereTangentChart h tangent t)=sqrt (1-t^2)*dot view h+t*dot view tangent
      unfold dot sphereTangentChart;ring
    · simp
  have ht := ((hd.const_mul 2).smul (sphereTangentChart_deriv h tangent)).sub_const view
  convert ht using 1
  · rfl
  · funext i
    simp only [sphereTangentChart_zero,reflectionDifferential,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem unitVisibleHalfDensity_area (view h x y : Vec)
    (hv : dot view view=1) (hvz : 0<view 2) (hx : dot x x=1) (hy : dot y y=1) (hh : dot h h=1)
    (hxy : dot x y=0) (hxh : dot x h=0) (hyh : dot y h=0) (hc : 0≤dot view h) :
    unitVisibleHalfDensity view h=
      uniformCapDensity view*sqrt (tangentGram (reflectionDifferential view h x) (reflectionDifferential view h y)) := by
  rw [reflectionDifferential_area view h x y hv hx hy hh hxy hxh hyh hc]
  exact unitVisibleHalfDensity_cap_pullback view h hv hvz hc

theorem unitVisibleHalfDensity_smith (view half : Vec) (hvz : 0<view 2) :
    unitVisibleHalfDensity view half=(1/π)*
      (1/(1+MtlxSpec.anisotropicSmithLambda 1 1 (view 0) (view 1) (view 2)))*max 0 (dot view half)/(view 2) := by
  have hn := MtlxSpec.anisotropicSmithG1_normalizer 1 1 (view 0) (view 1) (view 2) hvz
  calc
    _ = (1/π)*(MtlxSpec.anisotropicVisibleArea 1 1 (view 0) (view 1) (view 2))⁻¹*max 0 (dot view half) := by
      unfold unitVisibleHalfDensity;ring
    _ = _ := by rw [← hn];ring

noncomputable def capInputMeasure : Measure (ℝ×ℝ) :=
  ((volume:Measure ℝ).prod (volume:Measure ℝ)).restrict ((Set.Ico (0:ℝ) 1) ×ˢ (Set.Ico (0:ℝ) 1))

theorem capInputMeasure_probability : IsProbabilityMeasure capInputMeasure := by
  constructor
  simp [capInputMeasure,Measure.prod_prod,Real.volume_Ico]

theorem capHalf_measurable (view : Vec) : Measurable (capHalf view) := by
  apply Measurable.of_eval
  intro i
  unfold capHalf capRaw dot
  fun_prop

theorem capSample_continuous (view : Vec) : Continuous (fun p : ℝ×ℝ => capSample view p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [capSample,capPoint,capZ] <;> fun_prop

theorem capForward_measurable (view : Vec) : Measurable (fun p : ℝ×ℝ => capHalf view (capSample view p.1 p.2)) :=
  (capHalf_measurable view).comp (capSample_continuous view).measurable

noncomputable def capHalfSampleMeasure (view : Vec) : Measure Vec :=
  capInputMeasure.map (fun p => capHalf view (capSample view p.1 p.2))

theorem capHalfSampleMeasure_probability (view : Vec) : IsProbabilityMeasure (capHalfSampleMeasure view) := by
  exact (Measure.isProbabilityMeasure_map_iff (capForward_measurable view).aemeasurable).2 capInputMeasure_probability

theorem capHalfSampleMeasure_visible (view : Vec) (hv : dot view view=1) (hvz : 0<view 2) :
    ∀ᵐ half ∂capHalfSampleMeasure view, visibleHalfDomain view half := by
  have hn : Measurable (fun h : Vec => dot h h) := by unfold dot;fun_prop
  have hd : Measurable (fun h : Vec => dot view h) := by unfold dot;fun_prop
  have hp : MeasurableSet {h : Vec | visibleHalfDomain view h} := by
    exact (measurableSet_eq_fun hn measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply (2:Fin 3))).inter (measurableSet_lt measurable_const hd))
  apply (ae_map_iff (capForward_measurable view).aemeasurable hp).2
  unfold capInputMeasure
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ).prod (volume:Measure ℝ)) (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  exact capSample_half_visible view hv hvz p.1 p.2 hp.2.1 hp.2.2

end MtlxSpec.Transport
