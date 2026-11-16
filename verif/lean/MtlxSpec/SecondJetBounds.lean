import MtlxSpec.RealSecondJet
import MtlxSpec.MemoIdealRange

/-! Executable outward bounds for second-order arithmetic composition.
SPEC: MaterialX.PBRSpec.md L319-350
Input jets and real domain conditions must already be certified. No finite
roundoff or full material curvature claim is inferred from these operators.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure SecondJetBox where
  value : Enclosure
  first : Enclosure
  second : Enclosure

def SecondJetBox.ContainsAt (b : SecondJetBox) (j : RealSecondJet) (x : ℝ) : Prop :=
  b.value.Contains (j.value x) ∧ b.first.Contains (j.first x) ∧ b.second.Contains (j.second x)

structure SecondJetExpressions where
  value : Expr
  first : Expr
  second : Expr

def evaluateSecondJetBox (e : SecondJetExpressions) (env : Nat → Enclosure) : Option SecondJetBox := do
  let v ← e.value.idealRange env
  let d ← e.first.idealRange env
  let dd ← e.second.idealRange env
  some ⟨v,d,dd⟩

def evaluateSecondJetBoxMemo (e : SecondJetExpressions) (env : Nat → Enclosure) : Option SecondJetBox :=
  let nodes := (e.second.jetMemoOrder (e.first.jetMemoOrder (e.value.jetMemoOrder []))).reverse
  let cache := compileRangeMemoNodes env nodes []
  do
    let v ← rangeMemoGet env cache e.value
    let d ← rangeMemoGet env cache e.first
    let dd ← rangeMemoGet env cache e.second
    some ⟨v,d,dd⟩

theorem evaluateSecondJetBoxMemo_eq (e : SecondJetExpressions) (env : Nat → Enclosure) :
    evaluateSecondJetBoxMemo e env=evaluateSecondJetBox e env := by
  have hc := compileRangeMemoNodes_sound env
    (e.second.jetMemoOrder (e.first.jetMemoOrder (e.value.jetMemoOrder []))).reverse []
    (by intro e r h;simp at h)
  unfold evaluateSecondJetBoxMemo
  dsimp only
  rw [rangeMemoGet_eq env _ hc,rangeMemoGet_eq env _ hc,rangeMemoGet_eq env _ hc]
  rfl

theorem evaluateSecondJetBox_sound (e : SecondJetExpressions) (box : Nat → Enclosure)
    (env : Nat → ℝ) (he : ∀ i, (box i).Contains (env i)) (out : SecondJetBox)
    (h : evaluateSecondJetBox e box=some out) :
    out.value.Contains (e.value.real env) ∧ out.first.Contains (e.first.real env) ∧
    out.second.Contains (e.second.real env) := by
  unfold evaluateSecondJetBox at h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨dd,hdd,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨Expr.idealRange_sound _ _ _ he _ hv,Expr.idealRange_sound _ _ _ he _ hd,Expr.idealRange_sound _ _ _ he _ hdd⟩

def secondJetBoxEnv (a b : SecondJetBox) (i : Nat) : Enclosure :=
  (![a.value,a.first,a.second,b.value,b.first,b.second] : Fin 6 → Enclosure) ⟨i%6,Nat.mod_lt _ (by norm_num)⟩
noncomputable def secondJetRealEnv (f g : RealSecondJet) (x : ℝ) (i : Nat) : ℝ :=
  (![f.value x,f.first x,f.second x,g.value x,g.first x,g.second x] : Fin 6 → ℝ) ⟨i%6,Nat.mod_lt _ (by norm_num)⟩

theorem secondJetBoxEnv_contains (a b : SecondJetBox) (f g : RealSecondJet) (x : ℝ)
    (ha : a.ContainsAt f x) (hb : b.ContainsAt g x) :
    ∀ i, (secondJetBoxEnv a b i).Contains (secondJetRealEnv f g x i) := by
  have hf (i : Fin 6) :
      ((![a.value,a.first,a.second,b.value,b.first,b.second] : Fin 6 → Enclosure) i).Contains
      ((![f.value x,f.first x,f.second x,g.value x,g.first x,g.second x] : Fin 6 → ℝ) i) := by
    fin_cases i
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2
  exact fun i => hf _

def jetAddExpressions : SecondJetExpressions := ⟨.add (.var 0) (.var 3),.add (.var 1) (.var 4),.add (.var 2) (.var 5)⟩
def jetMulExpressions : SecondJetExpressions :=
  ⟨.mul (.var 0) (.var 3),
   .add (.mul (.var 1) (.var 3)) (.mul (.var 0) (.var 4)),
   .add (.add (.mul (.var 2) (.var 3)) (.mul (.mul exprTwo (.var 1)) (.var 4))) (.mul (.var 0) (.var 5))⟩
def jetInvExpressions : SecondJetExpressions :=
  ⟨.divide exprOne (.var 0),.divide (.neg (.var 1)) (exprSquare (.var 0)),
   .sub (.divide (.mul exprTwo (exprSquare (.var 1))) (.mul (exprSquare (.var 0)) (.var 0)))
     (.divide (.var 2) (exprSquare (.var 0)))⟩
def jetSqrtExpressions : SecondJetExpressions :=
  let r := Expr.sqrt (.var 0)
  ⟨r,.divide (.var 1) (.mul exprTwo r),
   .sub (.divide (.var 2) (.mul exprTwo r))
     (.divide (exprSquare (.var 1)) (.mul (.mul exprTwo exprTwo) (.mul (exprSquare r) r)))⟩

def secondJetAddBounds (a b : SecondJetBox) : Option SecondJetBox := evaluateSecondJetBox jetAddExpressions (secondJetBoxEnv a b)
def secondJetMulBounds (a b : SecondJetBox) : Option SecondJetBox := evaluateSecondJetBox jetMulExpressions (secondJetBoxEnv a b)
def secondJetInvBounds (a : SecondJetBox) : Option SecondJetBox := evaluateSecondJetBox jetInvExpressions (secondJetBoxEnv a a)
def secondJetSqrtBounds (a : SecondJetBox) : Option SecondJetBox := evaluateSecondJetBoxMemo jetSqrtExpressions (secondJetBoxEnv a a)

theorem secondJetAddBounds_sound (a b out : SecondJetBox) (h : secondJetAddBounds a b=some out)
    (f g : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) (hb : b.ContainsAt g x) :
    out.ContainsAt (f.add g) x := by
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a b f g x ha hb) out h
  simpa [SecondJetBox.ContainsAt,jetAddExpressions,Expr.real,secondJetRealEnv,RealSecondJet.add] using he

theorem secondJetMulBounds_sound (a b out : SecondJetBox) (h : secondJetMulBounds a b=some out)
    (f g : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) (hb : b.ContainsAt g x) :
    out.ContainsAt (f.mul g) x := by
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a b f g x ha hb) out h
  simpa [SecondJetBox.ContainsAt,jetMulExpressions,Expr.real,secondJetRealEnv,RealSecondJet.mul,exprTwo_real] using he

theorem secondJetInvBounds_sound (a out : SecondJetBox) (h : secondJetInvBounds a=some out)
    (f : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt f.inv x := by
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a a f f x ha ha) out h
  simpa [SecondJetBox.ContainsAt,jetInvExpressions,Expr.real,secondJetRealEnv,RealSecondJet.inv,
    exprOne_real,exprTwo_real,exprSquare,pow_succ] using he

theorem secondJetSqrtBounds_sound (a out : SecondJetBox) (h : secondJetSqrtBounds a=some out)
    (f : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt f.sqrt x := by
  unfold secondJetSqrtBounds at h
  rw [evaluateSecondJetBoxMemo_eq] at h
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a a f f x ha ha) out h
  simpa [SecondJetBox.ContainsAt,jetSqrtExpressions,Expr.real,secondJetRealEnv,RealSecondJet.sqrt,
    exprTwo_real,exprSquare,pow_succ,show (2:ℝ)*2=4 by norm_num] using he

def SecondJetBox.constant (v : Bits) : SecondJetBox := ⟨⟨v,v⟩,⟨0,0⟩,⟨0,0⟩⟩
def SecondJetBox.identity (input : Enclosure) : SecondJetBox := ⟨input,⟨oneBits,oneBits⟩,⟨0,0⟩⟩

theorem SecondJetBox.constant_sound (v : Bits) (hv : exponent v<255) (x : ℝ) :
    (SecondJetBox.constant v).ContainsAt (RealSecondJet.constant (Binary32.value v)) x := by
  have hz : (Enclosure.mk 0 0).Contains (0:ℝ) := by
    norm_num [Enclosure.Contains,Enclosure.Finite,exponent,magnitude,Binary32.value,toRat,sign,magnitudeRat,pow2]
  exact ⟨⟨⟨hv,hv⟩,le_rfl,le_rfl⟩,hz,hz⟩

theorem SecondJetBox.identity_sound (input : Enclosure) (x : ℝ) (hx : input.Contains x) :
    (SecondJetBox.identity input).ContainsAt RealSecondJet.identity x := by
  have hone : (Enclosure.mk oneBits oneBits).Contains (1:ℝ) := by
    norm_num [Enclosure.Contains,Enclosure.Finite,oneBits,exponent,magnitude,Binary32.value,toRat,sign,magnitudeRat,pow2]
  have hz : (Enclosure.mk 0 0).Contains (0:ℝ) := by
    norm_num [Enclosure.Contains,Enclosure.Finite,exponent,magnitude,Binary32.value,toRat,sign,magnitudeRat,pow2]
  exact ⟨hx,hone,hz⟩

def SecondJetBox.parameter (input : Enclosure) : SecondJetBox := ⟨input,⟨0,0⟩,⟨0,0⟩⟩

theorem SecondJetBox.parameter_sound (input : Enclosure) (c x : ℝ) (hc : input.Contains c) :
    (SecondJetBox.parameter input).ContainsAt (RealSecondJet.constant c) x := by
  have hz : (Enclosure.mk 0 0).Contains (0:ℝ) := by
    norm_num [Enclosure.Contains,Enclosure.Finite,exponent,magnitude,Binary32.value,toRat,sign,magnitudeRat,pow2]
  exact ⟨hc,hz,hz⟩

end MtlxSpec.Certified
