import MtlxSpec.AlbedoRationalWitnessExport

/-!
Untrusted candidate generation with hardware binary64 intervals.

`exportIdealRationalWitness` computes candidate node ranges with the binary32 enclosure model,
emulated in exact rationals; that is about 97 % of the generator's time. This module computes
the same candidates with `Float` intervals instead: every correctly rounded IEEE result is
widened by one ulp outward, then rounded outward to a multiple of `2^-61`, the scale of the
dyadic leaf checker. Nothing here is trusted: the rational checker accepts or rejects every
candidate, and the kernel checks the emitted certificate.
-/

namespace Gen.FloatWitness
open MtlxSpec.Certified MtlxSpec.Binary32

structure FI where
  lo : Float
  hi : Float

private def isFinite (x : Float) : Bool := !(x.isNaN || x.isInf)

/-- The next binary64 value towards `+∞` (`x` finite). -/
def nextUpF (x : Float) : Float :=
  if x == 0 then Float.ofBits 1
  else
    let b := x.toBits
    if x > 0 then Float.ofBits (b+1) else Float.ofBits (b-1)

def nextDownF (x : Float) : Float := -(nextUpF (-x))

/-- Outward rounding to the grid `2^-61`, exact in binary64: a value of magnitude at least
`2^-9` is already a multiple of `2^-61`; a smaller one scales to below `2^52`. -/
def gridDown (x : Float) : Float :=
  if x.abs < 0.001953125 then (x.scaleB 61).floor.scaleB (-61) else x
def gridUp (x : Float) : Float := -(gridDown (-x))

/-- Every node range is on the grid, so the checker sees the same child ranges. -/
private def onGrid (lo hi : Float) : Option FI :=
  let l := gridDown lo
  let h := gridUp hi
  if isFinite l && isFinite h && l ≤ h then some ⟨l,h⟩ else none

private def mk (lo hi : Float) : Option FI := onGrid (nextDownF lo) (nextUpF hi)

/-- An exact dyadic rational as a binary64 value (exact for binary32 values). -/
def ratToFloat (q : Rat) : Float :=
  (Float.ofInt q.num).scaleB (-(Int.ofNat q.den.log2))

/-- The exact rational value of a finite binary64 value. -/
def floatToRat (x : Float) : Rat :=
  let b := x.toBits
  let e := ((b >>> 52) &&& 0x7FF).toNat
  let f := (b &&& 0xFFFFFFFFFFFFF).toNat
  let m : Nat := if e = 0 then f else f + 2^52
  let k : Int := (if e = 0 then (1:Int) else e) - 1075
  let mag : Rat := if 0 ≤ k then (m * 2^k.toNat : Nat) else mkRat m (2^(-k).toNat)
  if b >>> 63 = 1 then -mag else mag

def ofEnclosure (e : Enclosure) : Option FI := onGrid (ratToFloat (value e.lower)) (ratToFloat (value e.upper))

def fadd (a b : FI) : Option FI := mk (a.lo+b.lo) (a.hi+b.hi)
def fsub (a b : FI) : Option FI := mk (a.lo-b.hi) (a.hi-b.lo)
def fneg (a : FI) : Option FI := some ⟨-a.hi,-a.lo⟩
def fmul (a b : FI) : Option FI :=
  let p := [a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi]
  mk (p.foldl min (a.lo*b.lo)) (p.foldl max (a.lo*b.lo))
def fsq (a : FI) : Option FI :=
  let hi := max (a.lo*a.lo) (a.hi*a.hi)
  if 0 ≤ a.lo then mk (a.lo*a.lo) hi
  else if a.hi ≤ 0 then mk (a.hi*a.hi) hi
  else onGrid 0 (nextUpF hi)
def finv (a : FI) : Option FI :=
  if 0 < a.lo || a.hi < 0 then mk (1/a.hi) (1/a.lo) else none
def fdiv (a b : FI) : Option FI := do fmul a (← finv b)
def fsqrt (a : FI) : Option FI :=
  if a.hi < 0 then none else
  let lo := if a.lo ≤ 0 then 0 else max 0 (nextDownF (Float.sqrt a.lo))
  onGrid lo (nextUpF (Float.sqrt a.hi))
def fnonneg (a : FI) : Option FI := some ⟨max 0 a.lo,max 0 a.hi⟩
def fhull (a b : FI) : FI := ⟨min a.lo b.lo,max a.hi b.hi⟩

abbrev FCache := List (Expr × Option FI)

def get (cache : FCache) (e : Expr) : Option FI :=
  match cache.find? (fun p => p.1 = e) with
  | some (_,r) => r
  | none => none

def node (box : Nat → Option FI) (cache : FCache) : Expr → Option FI
  | .var n => box n
  | .lit x => if exponent x < 255 then let v := ratToFloat (value x); onGrid v v else none
  | .neg a => do fneg (← get cache a)
  | .add a b => do fadd (← get cache a) (← get cache b)
  | .sub a b => do fsub (← get cache a) (← get cache b)
  | .mul a b => do
      let x ← get cache a
      if a = b then fsq x else fmul x (← get cache b)
  | .inv a => do finv (← get cache a)
  | .divide a b => do fdiv (← get cache a) (← get cache b)
  | .sqrt a => do fsqrt (← get cache a)
  | .ifLE0 c a b => do
      let cond ← get cache c
      if a = exprZero ∧ b = c then fnonneg cond
      else if cond.hi ≤ 0 then get cache a
      else if 0 < cond.lo then get cache b
      else return fhull (← get cache a) (← get cache b)

def toBounds (r : FI) : IntegralBounds := ⟨floatToRat r.lo,floatToRat r.hi⟩

def floatBox (box : Nat → Enclosure) (n : Nat) : Option FI :=
  if (box n).WellFormed then ofEnclosure (box n) else none

/-- Node ranges of `expr` and its subterms. -/
def evalFloat (box : Nat → Option FI) (expr : Expr) : FCache :=
  (expr.jetMemoOrder []).reverse.foldl (fun (c : FCache) e => (e,node box c e)::c) []

/-- Drop-in for `exportIdealRationalWitness`, from evaluated node ranges. -/
def witnessOf (cache : FCache) (expr : Expr) : List (Expr × IntegralBounds) :=
  let code := cache.reverse.filterMap fun (e,r) => r.map fun r => (e,toBounds r)
  pruneRationalWitness code expr

def exportFloatWitness (box : Nat → Option FI) (expr : Expr) : List (Expr × IntegralBounds) :=
  witnessOf (evalFloat box expr) expr

def boundsBox (box : Nat → Option FI) (n : Nat) : IntegralBounds :=
  match box n with
  | some r => toBounds r
  | none => ⟨1,0⟩

def exportOptionalFloat (box : Nat → Option FI) (expr : Expr) : Option RationalExpressionWitness :=
  let code := exportFloatWitness box expr
  if (checkRationalRangeWitness (boundsBox box) code expr).isSome then some code else none

/-! ### Compiled programs

The node order of an expression does not depend on the box, so each expression is compiled once
(top-level constants below) into an array of operations whose children are indices. -/

inductive POp where
  | var (n : Nat) | lit (x : Bits) | neg (a : Nat) | add (a b : Nat) | sub (a b : Nat)
  | mul (a b : Nat) | sq (a : Nat) | inv (a : Nat) | div (a b : Nat) | sqrt (a : Nat)
  | nonneg (c : Nat) | sel (c a b : Nat)
  deriving Inhabited

instance : Inhabited Expr := ⟨.var 0⟩

structure Prog where
  exprs : Array Expr
  ops : Array POp
  roots : Array Nat

private def indexOf (order : Array Expr) (e : Expr) : Nat := (order.findIdx? (· = e)).getD 0

/-- Compile `roots` (children before parents); untrusted, run once per expression. -/
def compile (roots : List Expr) : Prog :=
  let order := (roots.foldl (fun seen r => r.jetMemoOrder seen) []).reverse.toArray
  let ix := indexOf order
  let ops := order.map fun e => match e with
    | .var n => POp.var n
    | .lit x => .lit x
    | .neg a => .neg (ix a)
    | .add a b => .add (ix a) (ix b)
    | .sub a b => .sub (ix a) (ix b)
    | .mul a b => if a = b then .sq (ix a) else .mul (ix a) (ix b)
    | .inv a => .inv (ix a)
    | .divide a b => .div (ix a) (ix b)
    | .sqrt a => .sqrt (ix a)
    | .ifLE0 c a b => if a = exprZero ∧ b = c then .nonneg (ix c) else .sel (ix c) (ix a) (ix b)
  ⟨order,ops,roots.toArray.map ix⟩

def Prog.eval (p : Prog) (box : Nat → Option FI) : Array (Option FI) :=
  p.ops.foldl (init := Array.mkEmpty p.ops.size) fun r op =>
    let g (i : Nat) : Option FI := r.getD i none
    r.push <| match op with
    | .var n => box n
    | .lit x => if exponent x < 255 then let v := ratToFloat (value x); onGrid v v else none
    | .neg a => do fneg (← g a)
    | .add a b => do fadd (← g a) (← g b)
    | .sub a b => do fsub (← g a) (← g b)
    | .mul a b => do fmul (← g a) (← g b)
    | .sq a => do fsq (← g a)
    | .inv a => do finv (← g a)
    | .div a b => do fdiv (← g a) (← g b)
    | .sqrt a => do fsqrt (← g a)
    | .nonneg c => do fnonneg (← g c)
    | .sel c a b => do
        let cond ← g c
        if cond.hi ≤ 0 then g a
        else if 0 < cond.lo then g b
        else return fhull (← g a) (← g b)

/-- `pruneRationalWitness` on indices: the nodes the checker reads for `root`. -/
partial def Prog.mark (p : Prog) (r : Array (Option FI)) (need : Array Bool) (i : Nat) : Array Bool :=
  if need.getD i true then need else
  let need := need.set! i true
  match p.ops[i]! with
  | .var _ | .lit _ => need
  | .neg a | .inv a | .sqrt a | .sq a | .nonneg a => p.mark r need a
  | .add a b | .sub a b | .mul a b | .div a b => p.mark r (p.mark r need a) b
  | .sel c a b =>
      let need := p.mark r need c
      match r.getD c none with
      | some cond =>
          if cond.hi ≤ 0 then p.mark r need a
          else if 0 < cond.lo then p.mark r need b
          else p.mark r (p.mark r need a) b
      | none => p.mark r (p.mark r need a) b

/-- The witness for the given roots: needed nodes with a range, children first. -/
def Prog.witness (p : Prog) (r : Array (Option FI)) (roots : List Nat) : List (Expr × IntegralBounds) :=
  let need := roots.foldl (p.mark r) (Array.replicate p.ops.size false)
  (List.range p.ops.size).filterMap fun i =>
    if need[i]! then (r.getD i none).map fun x => (p.exprs[i]!,toBounds x) else none

/-- The witness of the root and its range. The ranges are built to satisfy the checker's
rules, so the rational re-check of `exportOptionalRationalRange` is left to the leaf check. -/
def Prog.optional (p : Prog) (box : Nat → Option FI) : Option (RationalExpressionWitness × FI) :=
  let r := p.eval box
  match r.getD p.roots[0]! none with
  | some range => some (p.witness r [p.roots[0]!],range)
  | none => none

def halfProg : Prog := compile [albedoHalfExpr 0,albedoHalfExpr 1,albedoHalfExpr 2]
def fresnelProg : Prog := compile [anisotropicFresnelExpr.substitute albedoPreparedScalarExpr]
def anisoRProg : Prog := compile [(anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr]
def anisoTProg : Prog := compile [(anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr]
def isoRProg : Prog := compile [(isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr]
def isoTProg : Prog := compile [isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr]

/-- `exportRationalAlbedoRange` with float candidates. -/
def exportFloatAlbedoRange (params : AlbedoParameterBox) (a b c d : Rat)
    (rProg : Prog := anisoRProg) (tProg : Prog := anisoTProg) : Option RationalAlbedoRangeWitness := do
  let trig ← certifyIdealAzimuthTrig a b
  let v ← rationalRealBand ((c+d)/2) ((d-c)/2)
  let box := floatBox (albedoCellBox params trig v)
  let hr := halfProg.eval box
  let half (k : Nat) : Option FI := hr.getD halfProg.roots[k]! none
  let _ ← half 0; let _ ← half 1; let _ ← half 2
  -- The checker's stage box: the checked half-vector ranges in slots 3–5.
  let stage : Nat → Option FI := fun i => match i with
    | 3 => half 0 | 4 => half 1 | 5 => half 2 | _ => box i
  let shared := halfProg.witness hr halfProg.roots.toList
  let fresnelRun := fresnelProg.optional stage
  let fresnel := fresnelRun.map (·.1)
  -- `checkOptionalUnitRange`: the range intersected with `[0,1]`, or `[0,1]` without a witness.
  let fBounds : IntegralBounds := match fresnelRun with
    | some (_,r) => (toBounds r).intersect ⟨0,1⟩
    | none => ⟨0,1⟩
  some {
    sine := ⟨value trig.sine.lower,value trig.sine.upper⟩
    cosine := ⟨value trig.cosine.lower,value trig.cosine.upper⟩
    half := fun _ => shared
    fresnel := fresnel
    reflection := if fBounds.upper=0 then none else (rProg.optional stage).map (·.1)
    transmission := if fBounds.lower=1 then none else (tProg.optional stage).map (·.1) }

def exportFloatIsotropicRange (params : AlbedoParameterBox) (a b c d : Rat) : Option RationalAlbedoRangeWitness :=
  if value (params 0).upper ≤ 1 ∧ d < 1 then exportFloatAlbedoRange params a b c d isoRProg isoTProg
  else exportFloatAlbedoRange params a b c d

end Gen.FloatWitness

