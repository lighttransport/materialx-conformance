import MtlxSpec.Extension.LightBsdfFilmMixed

/-! EXT-SUPPORT: EXT-004 — scaled stacks, device arithmetic and spectral contributions. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Stack MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def certSeries : List Mat32 → Mat32
  | [] => ⟨point 1,point 0,point 0,point 1⟩
  | m::ms => m.mul (certSeries ms)

theorem certSeries_ok {xs : List Mat32} {ms : List Matrix}
    (h : List.Forall₂ Mat32.encloses xs ms) : (certSeries xs).encloses (series ms) := by
  induction h with
  | nil => norm_num [certSeries,series,Mat32.encloses,point,B.covers]
  | cons hx _ ih => exact Mat32.mul_ok hx ih

def certNumerator (m : Mat32) (u v w : B) :=
  let x := (u.mul (m.a.add (m.b.mul w))).sub (m.d.mul v)
  let y := ((u.neg.mul m.b).mul v).sub ((m.d.mul w).sub m.c)
  sumSquares x y

theorem certNumerator_ok {a : Mat32} {m : Matrix} {u v w : B} {U V W : ℝ}
    (ha : a.encloses m) (hu : u.covers U) (hv : v.covers V) (hw : w.covers W) :
    (certNumerator a u v w).covers (terminal m U V W (-1)) := by
  obtain ⟨a,b,c,d⟩ := ha
  have hx := (hu.mul (a.add (b.mul hw))).sub (d.mul hv)
  have hy := ((hu.neg.mul b).mul hv).sub ((d.mul hw).sub c)
  simp only [terminal, neg_one_mul, ← sub_eq_add_neg, sq]
  exact (hx.mul hx).add (hy.mul hy)

def seriesCheck (xs : List Mat32) (u v w : B) (p ε : ℚ) : Prop :=
  let m := certSeries xs
  let delta := (m.a.mul m.d).add (m.b.mul m.c)
  gapCheck (certNumerator m u v w) ((((point 4).mul u).mul v).mul delta) p ε

instance (xs : List Mat32) (u v w : B) (p ε : ℚ) :
    Decidable (seriesCheck xs u v w p ε) := by unfold seriesCheck; infer_instance

theorem seriesCheck_ok {xs : List Mat32} {ms : List Matrix} {s U V W : ℝ}
    {u v w : B} {p ε : ℚ} (hs : 0 < s)
    (h : List.Forall₂ Mat32.encloses xs (ms.map (inUnits s)))
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W)
    (hm : 0 ≤ det (series ms)) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hc : seriesCheck xs u v w p ε) :
    (B.mk p ε).covers (reflectance (series ms) (s*U) (s*V) (s*W)) := by
  have hnum := certNumerator_ok (certSeries_ok h) hu hv hw
  obtain ⟨a,b,c,d⟩ := certSeries_ok h
  have hd := (a.mul d).add (b.mul c)
  change B.covers _ (det (series (ms.map (inUnits s)))) at hd
  rw [← units_series hs.ne',units_det hs.ne'] at hd
  exact shared_scale_check hs hu hv hd hnum hm hU hV hc

/-- Two quarter-wave matrices with admittances s and 2s. Both
squared sums tend to zero while their ratio remains 9/25. -/
def quarterPair : List Mat32 :=
  [⟨point 0,point 1,point 1,point 0⟩,⟨point 0,point (1/2),point 2,point 0⟩]

theorem quarterPair_check :
    seriesCheck quarterPair (point 1) (point 1) (point 0) (round32 (9/25)) (1/100000) ∧
    ¬ seriesCheck quarterPair (point 1) (point 1) (point 0) 1 (1/100000) := by
  decide +kernel

theorem quarterPair_ok (s : ℝ) (hs : 0 < s) :
    let ms : List Matrix := [⟨0,1/s,s,0⟩,⟨0,1/(2*s),2*s,0⟩]
    (B.mk (round32 (9/25)) (1/100000)).covers (reflectance (series ms) s s 0) := by
  intro ms
  have h : List.Forall₂ Mat32.encloses quarterPair (ms.map (inUnits s)) := by
    refine .cons ?_ (.cons ?_ .nil)
    all_goals norm_num [Mat32.encloses,point,B.covers,inUnits,hs.ne']
  have hd : 0 ≤ det (series ms) := by
    simp only [ms,series,det,product]
    field_simp
    norm_num
    exact hs.le
  have h0 : (point 0).covers 0 := by norm_num [point,B.covers]
  simpa using seriesCheck_ok hs h one one h0 hd zero_le_one zero_le_one quarterPair_check.1

/-- A mode may flush subnormal operands and results independently.
For a fused operation there is no intermediate product to flush. -/
structure DeviceMode where
  fused : Bool
  daz : Bool
  ftz : Bool

def flush32 (b : B) (enabled : Bool) :=
  if enabled && decide (|b.v| < 1/2^126) then observed b 0 else b

theorem flush32_ok {a : B} {x : ℝ} (ha : a.covers x) (f : Bool) :
    (flush32 a f).covers x := by
  unfold flush32
  split
  · exact observed_ok ha _
  · exact ha

def deviceMac (m : DeviceMode) (a b c : B) :=
  let x := flush32 a m.daz
  let y := flush32 b m.daz
  let z := flush32 c m.daz
  flush32 (if m.fused then x.fma y z
    else (flush32 (x.mul y) (m.ftz || m.daz)).add z) m.ftz

theorem deviceMac_ok {a b c : B} {X Y Z : ℝ} (ha : a.covers X)
    (hb : b.covers Y) (hc : c.covers Z) (m : DeviceMode) :
    (deviceMac m a b c).covers (X*Y+Z) := by
  have x := flush32_ok ha m.daz
  have y := flush32_ok hb m.daz
  have z := flush32_ok hc m.daz
  apply flush32_ok
  split
  · exact x.fma y z
  · exact (flush32_ok (x.mul y) _).add z

theorem flush_replay :
    let a := point (1/2^64)
    let c := point (1/2^125)
    let r := deviceMac ⟨false,true,true⟩ a a c
    r.v = c.v ∧ 1/2^128 ≤ r.e ∧
    (deviceMac ⟨true,true,true⟩ a a c).v = c.v+1/2^128 ∧
    (flush32 (point (1/2^126)) true).v = 1/2^126 := by
  decide +kernel

/-- Nearest quadrant for arbitrary rational turns. At an exact tie
either adjacent quadrant satisfies the existing phase theorem. -/
def quadrant (x : ℚ) := ⌊4*(x-⌊x⌋)+1/2⌋₊

theorem quadrant_ok (x : ℚ) : |residual x (quadrant x)| ≤ 1/2 := by
  have h := Int.floor_le x
  have hl := Nat.floor_le (show 0 ≤ 4*(x-⌊x⌋)+1/2 by linarith)
  have hu := Nat.lt_floor_add_one (4*(x-⌊x⌋)+1/2)
  unfold residual quadrant
  rw [abs_le]
  constructor <;> linarith

theorem phase_all {a : B} {x : ℝ} (ha : a.covers x) :
    (phase32 a (quadrant a.v)).1.covers (Real.cos (4*Real.pi*x)) ∧
    (phase32 a (quadrant a.v)).2.covers (Real.sin (4*Real.pi*x)) :=
  phase32_covers ha _ (quadrant_ok _)

/-- Divide the depth into k equal pieces. At k = 8 the upper
endpoint keeps decreasing through depth 128 instead of stopping at 16. -/
theorem decay_pieces (d : ℚ) (hd : 0 ≤ d) (k : ℕ) (hk : 0 < k) :
    ((decayLo (d/k)^k : ℚ):ℝ) ≤ Real.exp (-(d:ℝ)) ∧
    Real.exp (-(d:ℝ)) ≤ ((decayHi (d/k)^k : ℚ):ℝ) := by
  have h := decay_range (d/k) (by positivity)
  have h0 : (0:ℝ) ≤ decayLo (d/k) := by
    unfold decayLo
    split <;> positivity
  have he : Real.exp (-(d:ℝ)) = Real.exp (-((d/(k:ℚ):ℚ):ℝ))^k := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [he,Rat.cast_pow,Rat.cast_pow]
  exact ⟨pow_le_pow_left₀ h0 h.1 k, pow_le_pow_left₀ (Real.exp_pos _).le h.2 k⟩

theorem deep_decay (d : ℝ) (hd : 128 ≤ d) : Real.exp (-d) < 1/2^180 := by
  have h := (decay_pieces 128 (by decide) 8 (by decide)).2
  have hu : decayHi (128/8)^8 < 1/2^180 := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).mpr hu
  norm_num only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,Rat.cast_pow] at h hh ⊢
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg hd)) (h.trans_lt hh)

/-- SPEC: LightRT spt_kernel.h spt_shade. A continuous LightBSDF draw
multiplies throughput by the evaluated lane divided by its sampling density. -/
def bounce32 (t f pdf : B) := t.mul (f.divide pdf)

theorem film_bounce {a b c d e t pdf : B} {A B' C D E T P : ℝ}
    (ha : a.covers A) (hb : b.covers B') (hc : c.covers C)
    (hd : d.covers D) (he : e.covers E) (ht : t.covers T)
    (hp : pdf.covers P) (hs : pdf.e < pdf.v) (recip fused : Bool) :
    (bounce32 t (finish32 a b c d e recip fused) pdf).covers
      (T*((if recip then B'*(C+D)+A+E else B'*(C+D+E)+A)/P)) :=
  ht.mul ((finish32_ok ha hb hc hd he recip fused).divide hp hs)

def traceLane (t : B) (xs : List (B × B)) :=
  xs.foldl (fun a x => bounce32 a x.1 x.2) t

theorem traceLane_ok {t : B} {T : ℝ} (ht : t.covers T)
    {xs : List (B × B)} {ys : List (ℝ × ℝ)}
    (h : List.Forall₂ (fun x y => x.1.covers y.1 ∧ x.2.covers y.2 ∧ x.2.e < x.2.v) xs ys) :
    (traceLane t xs).covers (ys.foldl (fun a y => a*(y.1/y.2)) T) := by
  induction h generalizing t T with
  | nil => exact ht
  | cons h _ ih => exact ih (ht.mul (h.1.divide h.2.1 h.2.2))

/-- SPEC: LightRT spt_kernel.h spt_accum. Skipping nonpositive
radiance is equivalent to using zero for its contribution. -/
def positiveLane (l : B) : B := ⟨max 0 l.v,l.e⟩

theorem positiveLane_ok {l : B} {L : ℝ} (h : l.covers L) :
    (positiveLane l).covers (max 0 L) := by
  simp only [positiveLane,B.covers,Rat.cast_max,Rat.cast_zero]
  rcases le_total 0 (l.v:ℝ) with hx|hx <;> rcases le_total 0 L with hy|hy <;>
    simp only [max_eq_right,max_eq_left,hx,hy] <;>
    rw [abs_le] <;> constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

def laneWidth := (point 400).divide (point 4)

theorem laneWidth_ok : laneWidth.covers 100 := by
  have h := (point_covers 400).divide (point_covers 4) (by decide)
  norm_num at h
  exact h

/-- One XYZ component and the selected five-nanometre band. -/
def deposit (mode : DeviceMode) (xyz band l cmf : B) : B × B :=
  let r := positiveLane l
  let x := deviceMac mode (r.mul cmf) laneWidth xyz
  let b := band.add ((r.mul laneWidth).divide (point 5))
  if 0 < l.v then (x,b) else (observed x xyz.v, observed b band.v)

theorem deposit_ok {xyz band l cmf : B} {X S L C : ℝ}
    (hx : xyz.covers X) (hs : band.covers S) (hl : l.covers L) (hc : cmf.covers C)
    (mode : DeviceMode) :
    (deposit mode xyz band l cmf).1.covers (max 0 L*C*100+X) ∧
    (deposit mode xyz band l cmf).2.covers (S+max 0 L*100/5) := by
  have h := positiveLane_ok hl
  have x := deviceMac_ok (h.mul hc) laneWidth_ok hx mode
  have b := hs.add ((h.mul laneWidth_ok).divide
    (show (point 5).covers 5 by norm_num [point,B.covers]) (by decide))
  unfold deposit
  dsimp only
  split
  · exact ⟨x,b⟩
  · exact ⟨observed_ok x _,observed_ok b _⟩

/-- SPEC: LightRT spt_kernel.h environment miss without the optional
mirror clamp. The medium scale and MIS weight are prepared inputs. -/
def miss32 (mis t env medium : B) := ((mis.mul t).mul env).mul medium

theorem film_pixel {a b c d e t pdf mis env medium xyz band cmf : B}
    {A B' C D E T P M L K X S F : ℝ}
    {xs : List (B × B)} {ys : List (ℝ × ℝ)}
    (ha : a.covers A) (hb : b.covers B') (hc : c.covers C)
    (hd : d.covers D) (he : e.covers E) (ht : t.covers T)
    (hp : pdf.covers P) (hs : pdf.e < pdf.v) (recip fused : Bool)
    (h : List.Forall₂ (fun x y => x.1.covers y.1 ∧ x.2.covers y.2 ∧ x.2.e < x.2.v) xs ys)
    (hm : mis.covers M) (hl : env.covers L) (hk : medium.covers K)
    (hx : xyz.covers X) (hbnd : band.covers S) (hf : cmf.covers F) (mode : DeviceMode) :
    let f := finish32 a b c d e recip fused
    let radiance := miss32 mis (traceLane (bounce32 t f pdf) xs) env medium
    let out := deposit mode xyz band radiance cmf
    let f0 := if recip then B'*(C+D)+A+E else B'*(C+D+E)+A
    let t0 := ys.foldl (fun r y => r*(y.1/y.2)) (T*(f0/P))
    let r := max 0 (M*t0*L*K)
    out.1.covers (r*F*100+X) ∧ out.2.covers (S+r*100/5) := by
  have h1 := film_bounce ha hb hc hd he ht hp hs recip fused
  have h2 := traceLane_ok h1 h
  have h3 := ((hm.mul h2).mul hl).mul hk
  exact deposit_ok hx hbnd h3 hf mode

theorem pixel_replay :
    let f := finish32 (point (1/8)) (point (1/2)) (point (1/8)) (point (1/8))
      (point (1/8)) true false
    let t := traceLane (bounce32 (point 1) f (point (1/2))) [(point (1/4),point (1/2))]
    let l := miss32 (point 1) t (point 2) (point 1)
    let out := deposit ⟨false,false,false⟩ (point 0) (point 0) l (point (1/2))
    t.v = 3/8 ∧ out.1.v = 75/2 ∧ out.2.v = 15 ∧
      out.1.e < 1/10000 ∧ out.2.e < 1/10000 := by
  decide +kernel

/-- A pixel accumulates all lanes into XYZ and only matching wavelengths
into the tracked band. Bin membership is supplied by the path trace. -/
structure Contribution (α : Type) where
  radiance : α
  cmf : α
  inBand : Bool

def accumulate (mode : DeviceMode) (state : B × B) (x : Contribution B) :=
  let next := deposit mode state.1 state.2 x.radiance x.cmf
  (next.1, if x.inBand then next.2 else state.2)

noncomputable def accumulateReal (state : ℝ × ℝ) (x : Contribution ℝ) :=
  let r := max 0 x.radiance
  (r*x.cmf*100+state.1, if x.inBand then state.2+r*100/5 else state.2)

theorem pixel_fold {xs : List (Contribution B)} {ys : List (Contribution ℝ)}
    (h : List.Forall₂ (fun x y => x.radiance.covers y.radiance ∧ x.cmf.covers y.cmf ∧
      x.inBand = y.inBand) xs ys) (mode : DeviceMode)
    {p : B × B} {q : ℝ × ℝ} (hx : p.1.covers q.1) (hb : p.2.covers q.2) :
    let a := xs.foldl (accumulate mode) p
    let b := ys.foldl accumulateReal q
    a.1.covers b.1 ∧ a.2.covers b.2 := by
  induction h generalizing p q with
  | nil => exact ⟨hx,hb⟩
  | @cons x y _ _ h _ ih =>
    obtain ⟨h1,h2,h3⟩ := h
    obtain ⟨hx',hb'⟩ := deposit_ok hx hb h1 h2 mode
    apply ih (p := accumulate mode p x) (q := accumulateReal q y) hx'
    simp only [accumulate,accumulateReal,h3]
    split
    · exact hb'
    · exact hb

theorem repeated_lane_replay :
    let a : Contribution B := ⟨point (3/4),point (1/2),true⟩
    let b : Contribution B := ⟨point (-1),point (1/2),true⟩
    let c : Contribution B := ⟨point (3/4),point (1/2),false⟩
    let out := [a,b,a,a,c].foldl (accumulate ⟨false,false,false⟩) (point 0,point 0)
    out.1.v = 150 ∧ out.2.v = 45 := by
  decide +kernel

/-- Both orders of the replayed quarter waves have the same power.
One binary32 ULP at 9/25 is 2⁻²⁵. The total error also includes the
rounding of the reference value. -/
theorem pair_device_ok (s : ℝ) (hs : 0 < s) (rev : Bool) (p : ℚ)
    (hp : |p-round32 (9/25)| ≤ 1/2^25) :
    let a : Matrix := ⟨0,1/s,s,0⟩
    let b : Matrix := ⟨0,1/(2*s),2*s,0⟩
    let m := series (if rev then [b,a] else [a,b])
    (B.mk p (1/2^24)).covers (reflectance m s s 0) := by
  intro a b m
  have h : reflectance m s s 0 = 9/25 := by
    have h' := units_power hs.ne' m 1 1 0
    rw [mul_one,mul_zero] at h'
    rw [h']
    unfold m
    rw [units_series hs.ne']
    have ha : inUnits s a = ⟨0,1,1,0⟩ := by simp [a,inUnits,hs.ne']
    have hb : inUnits s b = ⟨0,1/2,2,0⟩ := by
      simp [b,inUnits,hs.ne']
    cases rev <;> norm_num [ha,hb,reflectance,series,product,terminal]
  rw [h]
  have he : |round32 (9/25)-9/25| ≤ 1/2^25 := by decide +kernel
  have hh : |p-9/25| ≤ 1/2^24 := by linarith [abs_sub_le p (round32 (9/25)) (9/25)]
  have hu := (Rat.cast_le (K := ℝ)).mpr hh
  norm_num [B.covers] at hu ⊢
  exact hu

/-- For a halfway case the upper nearest integer is odd precisely
when the lower one is even. This models rint on the exact fraction. -/
def evenQuadrant (x : ℚ) :=
  let q := quadrant x
  if residual x q = -1/2 ∧ q % 2 = 1 then q-1 else q

theorem evenQuadrant_ok (x : ℚ) :
    evenQuadrant x ≤ 4 ∧ |residual x (evenQuadrant x)| ≤ 1/2 := by
  have h := quadrant_ok x
  have hu : quadrant x ≤ 4 := by
    by_contra! hc
    have h5 : (5:ℚ) ≤ quadrant x := by exact_mod_cast (show 5 ≤ quadrant x by omega)
    unfold residual at h
    linarith [(abs_le.mp h).1,Int.lt_floor_add_one x]
  unfold evenQuadrant
  dsimp only
  split
  next he =>
    refine ⟨by omega,?_⟩
    have hq : 1 ≤ quadrant x := by omega
    have he' := he.1
    unfold residual at *
    rw [Nat.cast_sub hq,Nat.cast_one,abs_le]
    constructor <;> linarith
  exact ⟨hu,h⟩

theorem phase_even {a : B} {x : ℝ} (ha : a.covers x) :
    (phase32 a (evenQuadrant a.v)).1.covers (Real.cos (4*Real.pi*x)) ∧
    (phase32 a (evenQuadrant a.v)).2.covers (Real.sin (4*Real.pi*x)) :=
  phase32_covers ha _ (evenQuadrant_ok _).2

theorem quadrant_ties :
    [1/8,3/8,5/8,7/8,-1/8,1024+1/8].map evenQuadrant = [0,2,2,4,4,0] := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
