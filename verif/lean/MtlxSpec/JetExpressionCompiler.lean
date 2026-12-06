import MtlxSpec.NormalizeJetBounds

/-! Checked smooth-branch second-order compilation of real response expressions.
SPEC: MaterialX.PBRSpec.md L319-350
Reciprocal/sqrt domains and branch signs are checked. Actual derivative transfer
requires input correctness and enclosure throughout a neighborhood, not samples.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

inductive JetCode where
  | var : Nat → JetCode
  | lit : Bits → JetCode
  | neg : JetCode → JetCode
  | add : JetCode → JetCode → JetCode
  | mul : JetCode → JetCode → JetCode
  | inv : JetCode → JetCode
  | sqrt : JetCode → JetCode
  deriving Repr, DecidableEq

noncomputable def JetCode.jet (env : Nat → RealSecondJet) : JetCode → RealSecondJet
  | .var n => env n
  | .lit v => RealSecondJet.constant (value v)
  | .neg a => (a.jet env).neg
  | .add a b => (a.jet env).add (b.jet env)
  | .mul a b => (a.jet env).mul (b.jet env)
  | .inv a => (a.jet env).inv
  | .sqrt a => (a.jet env).sqrt

structure ExpressionJetCertificate where
  code : JetCode
  box : SecondJetBox

def ExpressionJetCertificate.SoundAt (c : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ) : Prop :=
  c.box.ContainsAt (c.code.jet env) x ∧ (c.code.jet env).CorrectAt x

def jetNegExpressions : SecondJetExpressions := ⟨.neg (.var 0),.neg (.var 1),.neg (.var 2)⟩
def secondJetNegBounds (a : SecondJetBox) : Option SecondJetBox :=
  evaluateSecondJetBox jetNegExpressions (secondJetBoxEnv a a)

theorem secondJetNegBounds_sound (a out : SecondJetBox) (h : secondJetNegBounds a=some out)
    (f : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt f.neg x := by
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a a f f x ha ha) out h
  simpa [SecondJetBox.ContainsAt,jetNegExpressions,Expr.real,secondJetRealEnv,RealSecondJet.neg] using he

def negateJetCertificate (c : ExpressionJetCertificate) : Option ExpressionJetCertificate := do
  let out ← secondJetNegBounds c.box
  some ⟨.neg c.code,out⟩
def addJetCertificates (a b : ExpressionJetCertificate) : Option ExpressionJetCertificate := do
  let out ← secondJetAddBounds a.box b.box
  some ⟨.add a.code b.code,out⟩
def multiplyJetCertificates (a b : ExpressionJetCertificate) : Option ExpressionJetCertificate := do
  if a.code=b.code then do
    let out ← secondJetSquareBounds a.box
    some ⟨.mul a.code a.code,out⟩
  else do
    let out ← secondJetMulBounds a.box b.box
    some ⟨.mul a.code b.code,out⟩
def invertJetCertificate (c : ExpressionJetCertificate) : Option ExpressionJetCertificate := do
  if value c.box.value.upper<0 ∨ 0<value c.box.value.lower then do
    let out ← secondJetInvBounds c.box
    some ⟨.inv c.code,out⟩
  else none
def sqrtJetCertificate (c : ExpressionJetCertificate) : Option ExpressionJetCertificate := do
  if 0<value c.box.value.lower then do
    let out ← secondJetSqrtBounds c.box
    some ⟨.sqrt c.code,out⟩
  else none

theorem negateJetCertificate_sound (c out : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ)
    (hc : c.SoundAt env x) (h : negateJetCertificate c=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x= -(c.code.jet env).value x := by
  unfold negateJetCertificate at h
  obtain ⟨box,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨⟨secondJetNegBounds_sound _ _ hb _ x hc.1,RealSecondJet.correct_neg _ x hc.2⟩,rfl⟩

theorem addJetCertificates_sound (a b out : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ)
    (ha : a.SoundAt env x) (hb : b.SoundAt env x) (h : addJetCertificates a b=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x=(a.code.jet env).value x+(b.code.jet env).value x := by
  unfold addJetCertificates at h
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨⟨secondJetAddBounds_sound _ _ _ hbox _ _ x ha.1 hb.1,RealSecondJet.correct_add _ _ x ha.2 hb.2⟩,rfl⟩

theorem multiplyJetCertificates_sound (a b out : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ)
    (ha : a.SoundAt env x) (hb : b.SoundAt env x) (h : multiplyJetCertificates a b=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x=(a.code.jet env).value x*(b.code.jet env).value x := by
  unfold multiplyJetCertificates at h
  split_ifs at h with heq
  · obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    refine ⟨⟨secondJetSquareBounds_sound _ _ hbox _ x ha.1,RealSecondJet.correct_mul _ _ x ha.2 ha.2⟩,?_⟩
    simp only [JetCode.jet,RealSecondJet.mul,heq]
  · obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    exact ⟨⟨secondJetMulBounds_sound _ _ _ hbox _ _ x ha.1 hb.1,RealSecondJet.correct_mul _ _ x ha.2 hb.2⟩,rfl⟩

theorem invertJetCertificate_sound (c out : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ)
    (hc : c.SoundAt env x) (h : invertJetCertificate c=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x=1/(c.code.jet env).value x := by
  unfold invertJetCertificate at h
  split_ifs at h with hp
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hn : (c.code.jet env).value x≠0 := by
    intro hz
    rcases hp with hp|hp
    · have hu : (value c.box.value.upper:ℝ)<0 := by exact_mod_cast hp
      linarith [hc.1.1.2.2]
    · have hl : (0:ℝ)<(value c.box.value.lower:ℝ) := by exact_mod_cast hp
      linarith [hc.1.1.2.1]
  exact ⟨⟨secondJetInvBounds_sound _ _ hbox _ x hc.1,RealSecondJet.correct_inv _ x hc.2 hn⟩,rfl⟩

theorem sqrtJetCertificate_sound (c out : ExpressionJetCertificate) (env : Nat → RealSecondJet) (x : ℝ)
    (hc : c.SoundAt env x) (h : sqrtJetCertificate c=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x=Real.sqrt ((c.code.jet env).value x) := by
  unfold sqrtJetCertificate at h
  split_ifs at h with hp
  obtain ⟨box,hbox,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hn : 0<(c.code.jet env).value x := by
    have hl : (0:ℝ)<(value c.box.value.lower:ℝ) := by exact_mod_cast hp
    exact hl.trans_le hc.1.1.2.1
  exact ⟨⟨secondJetSqrtBounds_sound _ _ hbox _ x hc.1,RealSecondJet.correct_sqrt _ x hc.2 hn⟩,rfl⟩

def certifyExpressionJets (box : Nat → SecondJetBox) : Expr → Option ExpressionJetCertificate
  | .var n => some ⟨.var n,box n⟩
  | .lit v => if exponent v<255 then some ⟨.lit v,SecondJetBox.constant v⟩ else none
  | .neg a => do
      let c ← certifyExpressionJets box a
      negateJetCertificate c
  | .add a b => do
      let c ← certifyExpressionJets box a
      let d ← certifyExpressionJets box b
      addJetCertificates c d
  | .sub a b => do
      let c ← certifyExpressionJets box a
      let d ← certifyExpressionJets box b
      let nd ← negateJetCertificate d
      addJetCertificates c nd
  | .mul a b => do
      let c ← certifyExpressionJets box a
      let d ← certifyExpressionJets box b
      multiplyJetCertificates c d
  | .inv a => do
      let c ← certifyExpressionJets box a
      invertJetCertificate c
  | .divide a b => do
      let c ← certifyExpressionJets box a
      let d ← certifyExpressionJets box b
      let inverse ← invertJetCertificate d
      multiplyJetCertificates c inverse
  | .sqrt a => do
      let c ← certifyExpressionJets box a
      sqrtJetCertificate c
  | .ifLE0 c a b => do
      let condition ← c.idealRange (fun i => (box i).value)
      if value condition.upper≤0 then certifyExpressionJets box a
      else if 0<value condition.lower then certifyExpressionJets box b else none

theorem certifyExpressionJets_sound (box : Nat → SecondJetBox) (expr : Expr)
    (env : Nat → RealSecondJet) (x : ℝ)
    (hb : ∀ i, (box i).ContainsAt (env i) x) (hf : ∀ i, (env i).CorrectAt x)
    (out : ExpressionJetCertificate) (h : certifyExpressionJets box expr=some out) :
    out.SoundAt env x ∧ (out.code.jet env).value x=expr.real (fun i => (env i).value x) := by
  induction expr generalizing out with
  | var n =>
    cases Option.some.inj h
    exact ⟨⟨hb n,hf n⟩,rfl⟩
  | lit v =>
    unfold certifyExpressionJets at h
    split_ifs at h with hv
    cases Option.some.inj h
    exact ⟨⟨SecondJetBox.constant_sound v hv x,RealSecondJet.correct_constant _ x⟩,rfl⟩
  | neg a ih =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    have hs := ih c hc
    have hn := negateJetCertificate_sound c out env x hs.1 h
    refine ⟨hn.1,?_⟩
    rw [hn.2,hs.2]
    rfl
  | add a b ia ib =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
    have hc := ia c hc
    have hd := ib d hd
    have hs := addJetCertificates_sound c d out env x hc.1 hd.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2,hd.2]
    rfl
  | sub a b ia ib =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨nd,hnd,h⟩ := bindSome_exists _ _ _ h
    have hc := ia c hc
    have hd := ib d hd
    have hn := negateJetCertificate_sound d nd env x hd.1 hnd
    have hs := addJetCertificates_sound c nd out env x hc.1 hn.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2,hn.2,hd.2]
    simp only [Expr.real,sub_eq_add_neg]
  | mul a b ia ib =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
    have hc := ia c hc
    have hd := ib d hd
    have hs := multiplyJetCertificates_sound c d out env x hc.1 hd.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2,hd.2]
    rfl
  | inv a ih =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    have hc := ih c hc
    have hs := invertJetCertificate_sound c out env x hc.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2]
    rfl
  | divide a b ia ib =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse,hi,h⟩ := bindSome_exists _ _ _ h
    have hc := ia c hc
    have hd := ib d hd
    have hi := invertJetCertificate_sound d inverse env x hd.1 hi
    have hs := multiplyJetCertificates_sound c inverse out env x hc.1 hi.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2,hi.2,hd.2]
    simp only [Expr.real,div_eq_mul_inv,one_mul]
  | sqrt a ih =>
    obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
    have hc := ih c hc
    have hs := sqrtJetCertificate_sound c out env x hc.1 h
    refine ⟨hs.1,?_⟩
    rw [hs.2,hc.2]
    rfl
  | ifLE0 c a b ic ia ib =>
    unfold certifyExpressionJets at h
    obtain ⟨condition,hc,h⟩ := bindSome_exists _ _ _ h
    have hcond := Expr.idealRange_sound c (fun i => (box i).value) (fun i => (env i).value x)
      (fun i => (hb i).1) condition hc
    split_ifs at h with hn hp
    · have hs := ia out h
      have hle : c.real (fun i => (env i).value x)≤0 :=
        hcond.2.2.trans (by exact_mod_cast hn)
      exact ⟨hs.1,by simpa only [Expr.real,if_pos hle] using hs.2⟩
    · have hs := ib out h
      have hgt : 0<c.real (fun i => (env i).value x) :=
        (by exact_mod_cast hp : (0:ℝ)<(value condition.lower:ℝ)).trans_le hcond.2.1
      exact ⟨hs.1,by simpa only [Expr.real,if_neg (not_le.mpr hgt)] using hs.2⟩

theorem certifyExpressionJets_actual_second (box : Nat → SecondJetBox) (expr : Expr)
    (env : Nat → RealSecondJet) (x : ℝ) (out : ExpressionJetCertificate)
    (h : certifyExpressionJets box expr=some out)
    (hneighborhood : ∀ᶠ t in nhds x, (∀ i, (box i).ContainsAt (env i) t) ∧ (∀ i, (env i).CorrectAt t)) :
    out.box.second.Contains (iteratedDeriv 2 (fun t => expr.real (fun i => (env i).value t)) x) := by
  have hs := certifyExpressionJets_sound box expr env x hneighborhood.self_of_nhds.1 hneighborhood.self_of_nhds.2 out h
  have he : (out.code.jet env).value =ᶠ[nhds x] (fun t => expr.real (fun i => (env i).value t)) :=
    hneighborhood.mono (fun t ht => (certifyExpressionJets_sound box expr env t ht.1 ht.2 out h).2)
  have hc : ∀ᶠ t in nhds x, (out.code.jet env).CorrectAt t :=
    hneighborhood.mono (fun t ht => (certifyExpressionJets_sound box expr env t ht.1 ht.2 out h).1.2)
  rw [← he.iteratedDeriv_eq 2,RealSecondJet.iteratedDeriv_two_of_eventually_correct _ _ hc]
  exact hs.1.1.2.2

end MtlxSpec.Certified
