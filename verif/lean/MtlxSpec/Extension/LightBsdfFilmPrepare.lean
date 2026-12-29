import MtlxSpec.Extension.LightBsdfFilmWalk32
import MtlxSpec.Extension.LightBsdfFilmIndex

/-! EXT-SUPPORT: EXT-004 — input enclosures for lb_stack_power.
Finite operations, separate roundings, active layers in traversal order.
The caller selects the matching optical branch and supplies the expf enclosure. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

def B.mag (a : B) : B := ⟨|a.v|,a.e⟩

theorem B.covers.mag {a : B} {x : ℝ} (ha : a.covers x) : a.mag.covers |x| := by
  simp only [B.mag,B.covers,Rat.cast_abs]
  exact (abs_abs_sub_abs_le _ _).trans ha

def tangent32 (n c : B) := (n.mul n).mul ((point 1).sub (c.mul c))

theorem tangent32_ok {n c : B} {N C : ℝ} (hn : n.covers N) (hc : c.covers C) :
    (tangent32 n c).covers (N*N*(1-C*C)) := (hn.mul hn).mul (one.sub (hc.mul hc))

def layerQ2 (f t : B) := (f.mul f).sub t

theorem layerRoot_ok {f t : B} {F T : ℝ} (hf : f.covers F) (ht : t.covers T)
    (h : Binary32.exponent (Binary32.roundRat (layerQ2 f t).mag.v).bits < 255)
    (hs : Binary32.sign (Binary32.roundRat (layerQ2 f t).mag.v).bits = false) :
    (root32 (layerQ2 f t).mag).covers (Real.sqrt |F*F-T|) :=
  root32_covers ((hf.mul hf).sub ht).mag (abs_nonneg _) h hs

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Common layer assembly for s and p. -/
def layer32 (p : Bool) (u v q2 f2 : B) : Mat32 :=
  let w := v.mul q2
  if p then ⟨u,v.mul f2,w.divide f2,u⟩ else ⟨u,v,w,u⟩

theorem layer32_ok (p : Bool) {u v q2 f2 : B} {U V Z F : ℝ}
    (hu : u.covers U) (hv : v.covers V) (hz : q2.covers Z) (hf : f2.covers F)
    (hp : positive f2) :
    (layer32 p u v q2 f2).encloses
      (if p then ⟨U,V*F,V*Z/F,U⟩ else ⟨U,V,V*Z,U⟩) := by
  cases p
  · exact ⟨hu,hv,hv.mul hz,hu⟩
  · exact ⟨hu,hv.mul hf,(hv.mul hz).divide hf hp,hu⟩

def phaseLayer (q d nm : B) (j : ℕ) : B × B :=
  let sc := halfPhase ((q.mul d).divide nm) j
  (sc.2,sc.1.divide q)

theorem phaseLayer_ok {q d nm : B} {Q D L : ℝ} (hq : q.covers Q) (hd : d.covers D)
    (hl : nm.covers L) (pq : positive q) (pl : positive nm) (j : ℕ)
    (hj : |residual ((q.mul d).divide nm).v j| ≤ 1/2) :
    (phaseLayer q d nm j).1.covers (Real.cos (2*Real.pi*(Q*D/L))) ∧
    (phaseLayer q d nm j).2.covers (Real.sin (2*Real.pi*(Q*D/L))/Q) := by
  have h := halfPhase_covers ((hq.mul hd).divide hl pl) j hj
  exact ⟨h.2,h.1.divide hq pq⟩

def evanescentV (e q : B) :=
  ((point 1).sub e).divide (((point 1).add e).mul q)

theorem evanescentV_ok {e q : B} {E Q : ℝ} (he : e.covers E) (hq : q.covers Q)
    (hp : positive (((point 1).add e).mul q)) :
    (evanescentV e q).covers ((1-E)/((1+E)*Q)) :=
  (one.sub he).divide ((one.add he).mul hq) hp

def smallV (d nm : B) := ((B.mk (13176795/2097152) (1/1000000)).mul d).divide nm

theorem smallV_ok {d nm : B} {D L : ℝ} (hd : d.covers D) (hl : nm.covers L)
    (pl : positive nm) : (smallV d nm).covers (2*Real.pi*D/L) := by
  have h : (B.mk (13176795/2097152) (1/1000000)).covers (2*Real.pi) := by
    norm_num [B.covers, abs_le]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  exact (h.mul hd).divide hl pl

def er32 (n k : B) := (n.mul n).sub (k.mul k)
def ei32 (n k : B) := ((point 2).mul n).mul k

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Use the residual certificate
on the returned pair, including the branch where hi vanishes. -/
def wave32 (re ei : B) : ℚ × ℚ :=
  let m := root32 (sumSquares re ei)
  let hi := root32 ((point (1/2)).mul (m.add re.mag))
  let lo := if 0 < hi.v then (((point (1/2)).mul ei).divide hi).v else 0
  if 0 ≤ re.v then (hi.v,lo) else (lo,hi.v)

theorem wave32_ok {n k t : B} {N K T : ℝ} (hn : n.covers N) (hk : k.covers K)
    (ht : t.covers T) (pn : 0 ≤ N) (pk : 0 ≤ K) (e : ℚ)
    (check : let a := (er32 n k).sub t
             let b := ei32 n k
             waveCheck a b (wave32 a b).1 (wave32 a b).2 e) :
    let r := wave32 ((er32 n k).sub t) (ei32 n k)
    (B.mk r.1 e).covers (passiveNormalWave N K T).re ∧
    (B.mk r.2 e).covers (passiveNormalWave N K T).im := by
  have h2 : (point 2).covers 2 := by norm_num [B.covers,point]
  exact waveCheck_covers pn pk (((hn.mul hn).sub (hk.mul hk)).sub ht)
    ((h2.mul hn).mul hk) check

def dual32 (qr qi er ei : B) : B × B :=
  let den := sumSquares er ei
  (((qr.mul er).add (qi.mul ei)).divide den, ((qi.mul er).sub (qr.mul ei)).divide den)

theorem dual32_ok {qr qi er ei : B} {R I A B' : ℝ} (hr : qr.covers R)
    (hi : qi.covers I) (ha : er.covers A) (hb : ei.covers B')
    (hp : positive (sumSquares er ei)) :
    (dual32 qr qi er ei).1.covers ((R*A+I*B')/(A*A+B'*B')) ∧
    (dual32 qr qi er ei).2.covers ((I*A-R*B')/(A*A+B'*B')) := by
  have h := (ha.mul ha).add (hb.mul hb)
  exact ⟨((hr.mul ha).add (hi.mul hb)).divide h hp,
    ((hi.mul ha).sub (hr.mul hb)).divide h hp⟩

/- A quarter wave at normal incidence with binary32 index and thickness. -/
theorem quarter_prepared :
    let f := point 2
    let f2 := f.mul f
    let z := layerQ2 f (tangent32 (point 1) (point 1))
    let q := root32 z.mag
    let uv := phaseLayer q (point 75) (point 600) 1
    let s := layer32 false uv.1 uv.2 z f2
    let p := layer32 true uv.1 uv.2 z f2
    q.v = 2 ∧ uv.1.v = 0 ∧ s.b.v = 1/2 ∧ s.c.v = 2 ∧
    p.b.v = 2 ∧ p.c.v = 1/2 ∧ s.c.e < 1/10000 ∧ p.c.e < 1/10000 := by
  decide +kernel

/- At n+ik = 1+2i the dual admittance is (1-2i)/5. Swapping the two
components of the root must fail the same residual test. -/
theorem absorbing_prepared :
    let er := er32 (point 1) (point 2)
    let ei := ei32 (point 1) (point 2)
    let re := er.sub (point 0)
    let q := wave32 re ei
    let y := dual32 ⟨q.1,1/500⟩ ⟨q.2,1/500⟩ er ei
    waveCheck re ei q.1 q.2 (1/500) ∧
    ¬ waveCheck re ei q.2 q.1 (1/500) ∧
    (sumSquares er ei).e < (sumSquares er ei).v ∧
    |y.1.v-1/5| ≤ y.1.e ∧ |y.2.v+2/5| ≤ y.2.e ∧
    y.1.e < 1/1000 ∧ y.2.e < 1/1000 := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
