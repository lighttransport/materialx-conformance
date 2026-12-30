import MtlxSpec.Extension.LightBsdfFilmExit
import MtlxSpec.Extension.LightBsdfFilmDecay

/-! EXT-SUPPORT: EXT-004 — contraction schedules and conditional stack bounds. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Stack MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

inductive Fuse where
  | separate | first | second

/-- SPEC: LightRT lightbsdf.h lb_stack_power. A sum of two products with
either one carried into the final rounding. Negate an input to subtract. -/
def dot32 (mode : Fuse) (a b c d : B) :=
  match mode with
  | .separate => (a.mul b).add (c.mul d)
  | .first => a.fma b (c.mul d)
  | .second => c.fma d (a.mul b)

theorem dot32_ok {a b c d : B} {x y z w : ℝ} (ha : a.covers x) (hb : b.covers y)
    (hc : c.covers z) (hd : d.covers w) (mode : Fuse) :
    (dot32 mode a b c d).covers (x*y+z*w) := by
  cases mode with
  | separate => exact (ha.mul hb).add (hc.mul hd)
  | first => exact ha.fma hb (hc.mul hd)
  | second => rw [add_comm]; exact hc.fma hd (ha.mul hb)

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Tiny terminal components
are divided by their shared peak before either norm is evaluated. -/
def contractedRatio (fn fd : Fuse) (x y z w : B) : B :=
  stackRatio (dot32 fn (x.sub z) (x.sub z) (y.sub w) (y.sub w)) (dot32 fd (x.add z) (x.add z) (y.add w) (y.add w))

theorem contractedRatio_ok (fn fd : Fuse) {x y z w : B} {X Y Z W R : ℝ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hf : (X+Z)^2+(Y+W)^2 ≤ 0 → R = 1) :
    (contractedRatio fn fd x y z w).covers R := by
  simp only [sq] at he hf
  exact stackRatio_covers (dot32_ok (hx.sub hz) (hx.sub hz) (hy.sub hw) (hy.sub hw) fn)
    (dot32_ok (hx.add hz) (hx.add hz) (hy.add hw) (hy.add hw) fd) hr he hf

theorem scaled_contracted (fn fd : Fuse) {x y z w : B} {X Y Z W R : ℝ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (p : ℚ) (hp : 0 < p) (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hf : (X+Z)^2+(Y+W)^2 ≤ 0 → R = 1) :
    (contractedRatio fn fd (x.divide (point p)) (y.divide (point p))
      (z.divide (point p)) (w.divide (point p))).covers R := by
  have h : (point p).e < (point p).v := hp
  have h0 : (0:ℝ) < p := by exact_mod_cast hp
  apply contractedRatio_ok fn fd (hx.divide (point_covers p) h) (hy.divide (point_covers p) h)
    (hz.divide (point_covers p) h) (hw.divide (point_covers p) h) hr
  · simp only [← sub_div,← add_div,div_pow,← add_div,he,mul_div_assoc]
  · simp only [← add_div,div_pow,div_le_iff₀ (show 0 < (p:ℝ)^2 by positivity),zero_mul]
    exact hf

def safeRatio (fn fd : Fuse) (x y z w : B) :=
  let p := max (max |x.v| |y.v|) (max |z.v| |w.v|)
  if 0 < p ∧ p < round32 (1/10^18) then
    contractedRatio fn fd (x.divide (point p)) (y.divide (point p))
      (z.divide (point p)) (w.divide (point p))
  else contractedRatio fn fd x y z w

theorem safeRatio_ok (fn fd : Fuse) {x y z w : B} {X Y Z W R : ℝ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hf : (X+Z)^2+(Y+W)^2 ≤ 0 → R = 1) :
    (safeRatio fn fd x y z w).covers R := by
  unfold safeRatio
  dsimp only
  split
  next hp => exact scaled_contracted fn fd hx hy hz hw _ hp.1 hr he hf
  exact contractedRatio_ok fn fd hx hy hz hw hr he hf

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Independent choices for
both inner products and both squared norms. -/
def mixedTerminal32 (fx ft : Bool) (fn fd : Fuse) (a b c d u v w : B) : B :=
  let x := u.mul (b.mac w a fx)
  let y := (u.neg.mul b).mul v
  let z := d.mul v
  let t := d.mac w c.neg ft
  safeRatio fn fd x y z t

theorem mixedTerminal32_ok (fx ft : Bool) (fn fd : Fuse) {a b c d u v w : B} {m : Matrix} {U V W : ℝ}
    (ha : a.covers m.a) (hb : b.covers m.b) (hc : c.covers m.c) (hd : d.covers m.d)
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W)
    (hm : 0 ≤ det m) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (mixedTerminal32 fx ft fn fd a b c d u v w).covers (reflectance m U V W) := by
  have hx := hu.mul (hb.mac hw ha fx)
  have hy := (hu.neg.mul hb).mul hv
  have hz := hd.mul hv
  have ht := hd.mac hw hc.neg ft
  rw [add_comm (m.b*W)] at hx
  rw [← sub_eq_add_neg] at ht
  apply safeRatio_ok fn fd hx hy hz ht (terminal_passive m U V W hm hU hV)
  · have he : terminal m U V W (-1) = reflectance m U V W * terminal m U V W 1 := by
        unfold reflectance
        dsimp only
        split
        next h => exact (div_mul_cancel₀ _ h.ne').symm
        have hn : 0 ≤ terminal m U V W (-1) := by unfold terminal; positivity
        have hg : 0 ≤ 4*U*V*det m := by positivity
        linarith [terminal_gap m U V W]
    simpa only [terminal,neg_one_mul,one_mul,← sub_eq_add_neg] using he
  · intro h
    have ht' : terminal m U V W 1 ≤ 0 := by simpa only [terminal,one_mul] using h
    simp [reflectance,not_lt.mpr ht']

structure Schedule where
  aa : Fuse
  bb : Fuse
  cc : Fuse
  dd : Fuse

def Mat32.contract (x y : Mat32) (p : Schedule) : Mat32 :=
  ⟨dot32 p.aa x.a y.a x.b.neg y.c, dot32 p.bb x.a y.b x.b y.d,
   dot32 p.cc x.c y.a x.d y.c, dot32 p.dd x.d y.d x.c.neg y.b⟩

theorem Mat32.contract_ok {x y : Mat32} {m n : Matrix} (hx : x.encloses m)
    (hy : y.encloses n) (p : Schedule) : (x.contract y p).encloses (product m n) := by
  obtain ⟨a,b,c,d⟩ := hx
  obtain ⟨e,f,g,h⟩ := hy
  refine ⟨?_,dot32_ok a f b h _,dot32_ok c e d g _,?_⟩
  · simpa only [contract,product,neg_mul,← sub_eq_add_neg] using dot32_ok a e b.neg g p.aa
  · simpa only [contract,product,neg_mul,← sub_eq_add_neg] using dot32_ok d h c.neg f p.dd

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Each layer may use its own
contraction choices. The terminal computation is supplied separately. -/
def mixedTrace (finish : Mat32 → B) (x : Mat32) : List (Mat32 × Schedule) → B
  | [] => finish x
  | (y,p)::ys =>
    let m := x.contract y p
    if 0 < m.scale then mixedTrace finish (m.rescale m.scale) ys else ⟨1,1⟩

theorem mixedTrace_ok {U V W : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (finish : Mat32 → B)
    (hf : ∀ x m, Mat32.encloses x m → 0 ≤ det m → (finish x).covers (reflectance m U V W))
    {xs : List (Mat32 × Schedule)} {ms : List Matrix}
    (h : List.Forall₂ (fun y n => y.1.encloses n) xs ms)
    {x : Mat32} {m : Matrix} (hx : x.encloses m) (hd : 0 ≤ det (ms.foldl product m)) :
    (mixedTrace finish x xs).covers (reflectance (ms.foldl product m) U V W) := by
  induction h generalizing m x with
  | nil => exact hf _ _ hx hd
  | @cons y n ys ns hy _ ih =>
    obtain ⟨y,p⟩ := y
    simp only [mixedTrace,List.foldl_cons]
    split
    next hs =>
      have he := Mat32.rescale_ok (Mat32.contract_ok hx hy p) hs
      have hp : (0:ℝ) < (x.contract y p).scale := by exact_mod_cast hs
      have hr := ih he (by
        rw [fold_scale,normalize_det]
        exact div_nonneg hd (sq_nonneg _))
      rwa [fold_scale,normalize_power _ _ _ _ _ hp.ne'] at hr
    have ht := terminal_passive _ _ _ W hd hU hV
    simp only [B.covers,Rat.cast_one,abs_le]
    change -1 ≤ 1 - reflectance (ns.foldl product (product m n)) U V W ∧ _
    simp only [List.foldl_cons] at ht
    constructor <;> linarith [ht.1,ht.2]

/-- A separate contraction schedule may be used at every layer and
at the terminal, including both squared norms after optional scaling. -/
theorem mixedStack_ok {u v w : B} {U V W : ℝ}
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (fx ft : Bool) (fn fd : Fuse)
    {xs : List (Mat32 × Schedule)} {ms : List Matrix}
    (h : List.Forall₂ (fun y n => y.1.encloses n) xs ms)
    {x : Mat32} {m : Matrix} (hx : x.encloses m) (hd : 0 ≤ det (ms.foldl product m)) :
    (mixedTrace (fun z => mixedTerminal32 fx ft fn fd z.a z.b z.c z.d u v w) x xs).covers
      (reflectance (ms.foldl product m) U V W) := by
  refine mixedTrace_ok hU hV _ ?_ h hx hd
  intro z a hz ha
  obtain ⟨a,b,c,d⟩ := hz
  exact mixedTerminal32_ok fx ft fn fd a b c d hu hv hw ha hU hV

/-- A denominator floor turns local radii into a common bound independent
of layer count. The floor applies to the computed, normalized denominator. -/
theorem power_uniform {n d : B} {N D R : ℝ} {δ ε : ℚ} (hn : n.covers N)
    (hd : d.covers D) (hr : R ∈ Set.Icc (0:ℝ) 1) (he : N = R*D)
    (hp : 0 < δ) (hl : δ ≤ d.v) (heps : n.e+d.e ≤ ε*δ) :
    |(n.v:ℝ)/d.v-R| ≤ (ε:ℝ) := by
  have ht : (0:ℝ) < d.v := by exact_mod_cast hp.trans_le hl
  have hn0 : 0 ≤ n.e := by exact_mod_cast (abs_nonneg _).trans hn
  have hd0 : 0 ≤ d.e := by exact_mod_cast (abs_nonneg _).trans hd
  have hε := nonneg_of_mul_nonneg_left ((add_nonneg hn0 hd0).trans heps) hp
  rw [div_sub' ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have h : (n.e:ℝ)+d.e ≤ (ε:ℝ)*d.v := by
    exact_mod_cast heps.trans (mul_le_mul_of_nonneg_left hl hε)
  rw [show (n.v:ℝ)-d.v*R = (n.v-N)-R*(d.v-D) by rw [he]; ring]
  refine (abs_sub _ _).trans ((add_le_add hn ?_).trans h)
  rw [abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans hd

/-- Passivity prevents cancellation of both sums. The squared norm of
each exact component is bounded by the incident denominator. -/
theorem passive_component {X Y Z W R : ℝ}
    (hr : R ≤ 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2)) :
    X^2+Y^2+Z^2+W^2 ≤ (X+Z)^2+(Y+W)^2 := by
  have h := mul_le_of_le_one_left (show 0 ≤ (X+Z)^2+(Y+W)^2 by positivity) hr
  rw [← he] at h
  linarith

/-- Squared magnitude certified by an observed component and its radius. -/
def componentFloor (a : B) := (max 0 (|a.v|-a.e))^2

theorem component_floor {a : B} {A : ℝ} (ha : a.covers A) : (componentFloor a : ℝ) ≤ A^2 := by
  have hl : ((max 0 (|a.v|-a.e) : ℚ):ℝ) ≤ |A| := by
    push_cast
    exact max_le (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub (a.v:ℝ) A,
      show |(a.v:ℝ)-A| ≤ a.e from ha])
  have hp := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at hp
  unfold componentFloor
  rwa [Rat.cast_pow]

def terminalFloor (x y z w d : B) :=
  componentFloor x + componentFloor y + componentFloor z + componentFloor w - d.e

/-- Component enclosures replace the assumed denominator floor. Charge
the denominator radius once, after summing all four lower bounds. -/
theorem power_from_components {x y z w n d : B} {X Y Z W R : ℝ} {ε : ℚ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (hn : n.covers ((X-Z)^2+(Y-W)^2)) (hd : d.covers ((X+Z)^2+(Y+W)^2))
    (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hp : 0 < terminalFloor x y z w d)
    (heps : n.e+d.e ≤ ε*terminalFloor x y z w d) :
    0 < d.v ∧ |(n.v:ℝ)/d.v-R| ≤ (ε:ℝ) ∧
    (B.mk (stackRatio n d).v (rnd (n.v/d.v) ε).e).covers R := by
  have hl : terminalFloor x y z w d ≤ d.v := by
    have h : (terminalFloor x y z w d : ℝ) ≤ d.v := by
      unfold terminalFloor
      push_cast
      linarith [passive_component hr.2 he, component_floor hx, component_floor hy,
        component_floor hz, component_floor hw, (abs_le.mp hd).1]
    exact_mod_cast h
  have hdv := hp.trans_le hl
  have h := power_uniform hn hd hr he hp hl heps
  refine ⟨hdv,h,?_⟩
  rw [← Rat.cast_div] at h
  unfold stackRatio
  rw [ite_eq_left hdv]
  exact clip_covers (rnd_covers h) hr

/-- At a matched tiny exit the unscaled squared sums vanish. Scaling
restores both a positive floor and the correct zero reflection. -/
theorem tiny_terminal_replay :
    let a := point (1/2^100)
    let b := point 0
    let x := a.divide a
    let y := b.divide a
    let d := dot32 .second (x.add x) (x.add x) (y.add y) (y.add y)
    (terminal32 a b a b).v = 1 ∧
    19/10 < terminalFloor x y x y d ∧
    (safeRatio .first .second a b a b).v = 0 ∧
    (safeRatio .first .second a b a b).e < 1/100000 := by
  decide +kernel

/-- Independent real indices can collapse onto one prepared value. -/
theorem collapsed_input :
    let i : ℚ := 1+1/2^25
    let c : ℚ := 1/2^14
    round32 i = 1 ∧ 1-i*i*(1-c*c) < 0 ∧ 0 < 1-round32 i*round32 i*(1-c*c) := by
  decide +kernel

/-- A positive common scale protects the modulus of the complex
radicand without changing its exact value. -/
theorem wave_mod_scaled (x y m : ℝ) (hm : 0 < m) :
    m * Real.sqrt ((x/m)^2+(y/m)^2) = Real.sqrt (x^2+y^2) := by
  nth_rw 1 [← Real.sqrt_sq hm.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- Strictly absorbing near a vanishing real radicand, a scaled 1+i
root is checked by both component residuals. Swapping in zero must fail. -/
theorem small_absorption :
    let t : ℚ := 1/2^60
    waveCheck (point 0) (point (2*t*t)) t t 0 ∧
      ¬ waveCheck (point 0) (point (2*t*t)) 0 0 t := by
  decide +kernel

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Check a returned power
against bounds on N and the independent passive gap G = D - N.
Cross products avoid division even when both intervals contain zero. -/
def gapCheck (n g : B) (p ε : ℚ) : Prop :=
  let l := p-ε
  let h := p+ε
  (l ≤ 0 ∨ (l ≤ 1 ∧ l*(g.v+g.e) ≤ (1-l)*(n.v-n.e))) ∧
  (1 ≤ h ∨ (0 ≤ h ∧ 0 < g.v-g.e ∧ (1-h)*(n.v+n.e) ≤ h*(g.v-g.e)))

instance (n g : B) (p ε : ℚ) : Decidable (gapCheck n g p ε) := by
  unfold gapCheck
  infer_instance

theorem gapCheck_ok {n g : B} {p ε : ℚ} {N D R : ℝ}
    (hn : n.covers N) (hg : g.covers (D-N)) (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : N = R*D) (hf : D ≤ 0 → R = 1) (hc : gapCheck n g p ε) :
    (B.mk p ε).covers R := by
  obtain ⟨hl,hu⟩ := hc
  obtain ⟨hnl,hnu⟩ := abs_le.mp hn
  obtain ⟨hgl,hgu⟩ := abs_le.mp hg
  simp only [B.covers, abs_le]
  constructor
  · rcases hu with h|⟨h,hg0,hm⟩
    · have hh : (1:ℝ) ≤ p+ε := by exact_mod_cast h
      linarith [hr.2]
    have hh : (0:ℝ) ≤ p+ε := by exact_mod_cast h
    have hp : (0:ℝ) < g.v-g.e := by exact_mod_cast hg0
    have hb : (1-((p:ℝ)+ε))*(n.v+n.e) ≤ (p+ε)*(g.v-g.e) := by exact_mod_cast hm
    by_cases ht : 1 ≤ (p:ℝ)+ε
    · linarith [hr.2]
    have hd : 0 < D := by
      by_contra! h
      rw [hf h,one_mul] at he
      linarith
    have hl := mul_le_mul_of_nonneg_left (show N ≤ (n.v:ℝ)+n.e by linarith)
      (sub_nonneg.mpr (le_of_not_ge ht))
    have hu' := mul_le_mul_of_nonneg_left (show (g.v:ℝ)-g.e ≤ D-N by linarith) hh
    have : R ≤ (p:ℝ)+ε := by
      apply le_of_mul_le_mul_right _ hd
      linarith
    linarith
  · rcases hl with h|⟨h,hm⟩
    · have hh : (p:ℝ)-ε ≤ 0 := by exact_mod_cast h
      linarith [hr.1]
    have hh : (p:ℝ)-ε ≤ 1 := by exact_mod_cast h
    have hb : ((p:ℝ)-ε)*(g.v+g.e) ≤ (1-(p-ε))*(n.v-n.e) := by exact_mod_cast hm
    by_cases ht : (p:ℝ)-ε ≤ 0
    · linarith [hr.1]
    by_cases hd : D ≤ 0
    · linarith [hf hd]
    have hl' := mul_le_mul_of_nonneg_left (show (n.v:ℝ)-n.e ≤ N by linarith)
      (sub_nonneg.mpr hh)
    have hu' := mul_le_mul_of_nonneg_left (show D-N ≤ (g.v:ℝ)+g.e by linarith)
      (le_of_not_ge ht)
    have : (p:ℝ)-ε ≤ R := by
      apply le_of_mul_le_mul_right _ (lt_of_not_ge hd)
      linarith
    linarith

/-- Use a determinant enclosure independent of the terminal squared
sums. The returned power can come from either branch of the device guard. -/
theorem stack_gap_check {m : Matrix} {U V W : ℝ} {u v detB n : B} {p ε : ℚ}
    (hu : u.covers U) (hv : v.covers V) (hd : detB.covers (det m))
    (hn : n.covers (terminal m U V W (-1))) (hm : 0 ≤ det m)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hc : gapCheck n ((((point 4).mul u).mul v).mul detB) p ε) :
    (B.mk p ε).covers (reflectance m U V W) := by
  have hg := (((point_covers 4).mul hu).mul hv).mul hd
  norm_num at hg
  rw [← terminal_gap m U V W] at hg
  apply gapCheck_ok hn hg (terminal_passive m U V W hm hU hV) _ _ hc
  · unfold reflectance
    dsimp only
    split
    next h => exact (div_mul_cancel₀ _ h.ne').symm
    have hn0 : 0 ≤ terminal m U V W (-1) := by unfold terminal; positivity
    have hgap : 0 ≤ 4*U*V*det m := by positivity
    linarith [terminal_gap m U V W]
  · intro h
    simp [reflectance,not_lt.mpr h]

/-- A vanishing gap certifies full reflection even if the numerator
interval contains zero. A positive gap instead resolves a small numerator.
The last two checks protect the zero-denominator convention. -/
theorem gap_replay :
    let t : ℚ := 1/2^100
    let n : B := ⟨0,t⟩
    gapCheck n (point 0) 1 0 ∧
    gapCheck n (point (2^20*t)) 0 (1/2^20) ∧
    ¬ gapCheck n (point 0) 0 (1/2^20) ∧
    ¬ gapCheck n n 1 (1/2^20) := by
  decide +kernel

/-- Change the admittance unit before enclosing the matrix. This is
a reference transformation, with no division in the device code. -/
noncomputable def inUnits (s : ℝ) (m : Matrix) : Matrix :=
  ⟨m.a, s*m.b, m.c/s, m.d⟩

theorem units_product {s : ℝ} (hs : s ≠ 0) (m n : Matrix) :
    inUnits s (product m n) = product (inUnits s m) (inUnits s n) := by
  simp only [inUnits,product,Matrix.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

theorem units_series {s : ℝ} (hs : s ≠ 0) (ms : List Matrix) :
    inUnits s (series ms) = series (ms.map (inUnits s)) := by
  induction ms with
  | nil => simp [series,inUnits]
  | cons x xs ih => simp only [List.map_cons,series,units_product hs,ih]

theorem units_det {s : ℝ} (hs : s ≠ 0) (m : Matrix) :
    det (inUnits s m) = det m := by
  unfold det inUnits
  dsimp
  field_simp

theorem units_terminal {s : ℝ} (hs : s ≠ 0) (m : Matrix) (u v w sign : ℝ) :
    terminal m (s*u) (s*v) (s*w) sign =
      s^2 * terminal (inUnits s m) u v w sign := by
  simp only [terminal,inUnits]
  field_simp

theorem units_power {s : ℝ} (hs : s ≠ 0) (m : Matrix) (u v w : ℝ) :
    reflectance m (s*u) (s*v) (s*w) = reflectance (inUnits s m) u v w := by
  simp only [reflectance,units_terminal hs,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hs),
    mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

/-- Both N and G may approach zero with s². Only the transformed numerator
and unscaled determinant need enclosures, with no lower bound on s. -/
theorem shared_scale_check {ms : List Matrix} {s U V W : ℝ} {u v detB n : B} {p ε : ℚ}
    (hs : 0 < s) (hu : u.covers U) (hv : v.covers V) (hd : detB.covers (det (series ms)))
    (hn : n.covers (terminal (series (ms.map (inUnits s))) U V W (-1)))
    (hm : 0 ≤ det (series ms)) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hc : gapCheck n ((((point 4).mul u).mul v).mul detB) p ε) :
    (B.mk p ε).covers (reflectance (series ms) (s*U) (s*V) (s*W)) := by
  rw [units_power hs.ne']
  rw [← units_series hs.ne'] at hn
  exact stack_gap_check hu hv (by rwa [units_det hs.ne']) hn
    (by rwa [units_det hs.ne']) hU hV hc

/-- Empty stack with a 2:1 admittance ratio. Use the power actually
returned by the tiny binary32 replay as the candidate for every positive
reference scale. No fixed absolute denominator threshold suffices. -/
def tinyPower : ℚ :=
  (safeRatio .first .second (point (1/2^100)) (point 0) (point (2/2^100)) (point 0)).v

theorem shared_scale_replay (s : ℝ) (hs : 0 < s) :
    (B.mk tinyPower (1/1000000)).covers (reflectance (series []) s (2*s) 0) := by
  have h : (B.mk tinyPower (1/1000000)).covers
      (reflectance (series []) (s*1) (s*2) (s*0)) := by
    apply shared_scale_check (u := point 1) (v := point 2) (detB := point 1) (n := point 1) hs
    · norm_num [point,B.covers]
    · norm_num [point,B.covers]
    · norm_num [point,B.covers,series,det]
    · norm_num [point,B.covers,series,terminal]
    · norm_num [series,det]
    · norm_num
    · norm_num
    · decide +kernel
  simpa only [mul_one,mul_zero,mul_comm s 2] using h

/-- The zero endpoint follows the guard, so dropping positivity would
certify a false result. Independent loose intervals also fail. -/
theorem shared_scale_controls :
    reflectance (series []) 0 0 0 = 1 ∧
    ¬ (B.mk tinyPower (1/1000000)).covers 1 ∧
    ¬ gapCheck ⟨0,1⟩ ⟨0,8⟩ tinyPower (1/1000000) := by
  refine ⟨by norm_num [reflectance,series,terminal],?_,by decide +kernel⟩
  have h : tinyPower < 1/2 := by decide +kernel
  have h' : (tinyPower:ℝ) < 1/2 := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr h
    norm_num at ht
    exact ht
  simp only [B.covers,abs_le]
  push_cast
  intro hc
  linarith

end MtlxSpec.Extension.LightBsdfFilm.F32
