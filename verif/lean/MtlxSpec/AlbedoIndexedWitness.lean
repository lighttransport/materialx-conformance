import MtlxSpec.AlbedoDyadicWitness

/-!
# Indexed albedo witnesses: the dyadic check without expression lookups

The dyadic checker (`AlbedoDyadicWitness`) stores the bounds of a witness in a cache keyed by
`Expr`. Every child lookup compares deep expressions in the kernel, and that comparison
dominates the cost of a leaf.

Every witness of one kind has the same node sequence (a handful of shapes per kind). This
module stores such a sequence once as a program (`List IOp`) whose operations refer to their
children by offset (`0` = the previous node). A leaf then stores only its bounds, and
`runI` checks them with list indexing only.

The bridge is proved once: `IOp.ok` and `shapeExprs` make the program's expressions
pairwise distinct and well formed (checked once per shape, by `decide`), and `runI_strict`
shows that a successful indexed run leaves the existing `Expr`-keyed checker returning
exactly the same bounds for every node. The fast wrappers below mirror the dyadic ones and
each implies its counterpart, so an indexed leaf is a `ValidatedAlbedoLeaf` of the existing
cached format and every soundness theorem applies unchanged.
-/
namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup

/-- One node of an indexed program. Children are offsets back from the node (`0` = previous). -/
inductive IOp where
  | var (n : Nat)
  | lit (x : MtlxSpec.Binary32.Bits)
  | neg (a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | sq (a : Nat)
  | inv (a : Nat)
  | div (a b : Nat)
  | sqrt (a : Nat)
  | nonneg (c : Nat)
  | sel (c a b : Nat)
  /-- `ifLE0` whose condition is decided `≤ 0`; the other branch `b` is not checked. -/
  | selA (c a : Nat) (b : Expr)
  /-- `ifLE0` whose condition is decided `> 0`; the other branch `a` is not checked. -/
  | selB (c : Nat) (a : Expr) (b : Nat)
  deriving DecidableEq, Repr

/-- The expression of a node, given the expressions of the earlier nodes (most recent first). -/
def IOp.expr (es : List Expr) : IOp → Expr
  | .var n => .var n
  | .lit x => .lit x
  | .neg a => .neg (es.getD a exprZero)
  | .add a b => .add (es.getD a exprZero) (es.getD b exprZero)
  | .sub a b => .sub (es.getD a exprZero) (es.getD b exprZero)
  | .mul a b => .mul (es.getD a exprZero) (es.getD b exprZero)
  | .sq a => .mul (es.getD a exprZero) (es.getD a exprZero)
  | .inv a => .inv (es.getD a exprZero)
  | .div a b => .divide (es.getD a exprZero) (es.getD b exprZero)
  | .sqrt a => .sqrt (es.getD a exprZero)
  | .nonneg c => .ifLE0 (es.getD c exprZero) exprZero (es.getD c exprZero)
  | .sel c a b => .ifLE0 (es.getD c exprZero) (es.getD a exprZero) (es.getD b exprZero)
  | .selA c a b => .ifLE0 (es.getD c exprZero) (es.getD a exprZero) b
  | .selB c a b => .ifLE0 (es.getD c exprZero) a (es.getD b exprZero)

/-- Children in range, and the node is read by `Expr.dyadicShallow` the way `IOp.check` reads it. -/
def IOp.ok (es : List Expr) : IOp → Bool
  | .var _ => true
  | .lit _ => true
  | .neg a => decide (a < es.length)
  | .add a b => decide (a < es.length) && decide (b < es.length)
  | .sub a b => decide (a < es.length) && decide (b < es.length)
  | .mul a b => decide (a < es.length) && decide (b < es.length) &&
      !decide (es.getD a exprZero = es.getD b exprZero)
  | .sq a => decide (a < es.length)
  | .inv a => decide (a < es.length)
  | .div a b => decide (a < es.length) && decide (b < es.length)
  | .sqrt a => decide (a < es.length)
  | .nonneg c => decide (c < es.length)
  | .sel c a b => decide (c < es.length) && decide (a < es.length) && decide (b < es.length) &&
      !decide (es.getD a exprZero = exprZero ∧ es.getD b exprZero = es.getD c exprZero)
  | .selA c a b => decide (c < es.length) && decide (a < es.length) &&
      !decide (es.getD a exprZero = exprZero ∧ b = es.getD c exprZero)
  | .selB c a b => decide (c < es.length) && decide (b < es.length) &&
      !decide (a = exprZero ∧ es.getD b exprZero = es.getD c exprZero)

/-- The node expressions of a well-formed program (most recent first), all distinct. -/
def shapeExprs : List Expr → List IOp → Option (List Expr)
  | es, [] => some es
  | es, op :: ops =>
      if op.ok es && !es.contains (op.expr es) then shapeExprs (op.expr es :: es) ops else none

/-- The `Expr`-keyed dyadic witness an indexed program and its bounds stand for. -/
def buildWitness : List Expr → List IOp → List DBounds → DyadicExpressionWitness
  | es, op :: ops, c :: cs => (op.expr es, c) :: buildWitness (op.expr es :: es) ops cs
  | _, _, _ => []

/-- The integer check of one node against the bounds of the earlier nodes (most recent first). -/
def IOp.check (box : Nat → BoxEntry) (acc : List DBounds) (c : DBounds) : IOp → Bool
  | .var n => dVarBox c (box n)
  | .lit x => dPoint c (Binary32.value x)
  | .neg a => match acc[a]? with | some x => dNeg c x | none => false
  | .add a b => match acc[a]?, acc[b]? with | some x, some y => dAdd c x y | _, _ => false
  | .sub a b => match acc[a]?, acc[b]? with | some x, some y => dSub c x y | _, _ => false
  | .mul a b => match acc[a]?, acc[b]? with | some x, some y => dMul c x y | _, _ => false
  | .sq a => match acc[a]? with | some x => dSquare c x | none => false
  | .inv a => match acc[a]? with | some x => dInv c x | none => false
  | .div a b => match acc[a]?, acc[b]? with | some x, some y => dDiv c x y | _, _ => false
  | .sqrt a => match acc[a]? with | some x => dSqrt c x | none => false
  | .nonneg k => match acc[k]? with | some x => dNonneg c x | none => false
  | .sel k a b => match acc[k]?, acc[a]?, acc[b]? with
    | some cond, some x, some y =>
      if cond.upper ≤ 0 then dSubset c x
      else if 0 < cond.lower then dSubset c y
      else dSubset c x && dSubset c y
    | _, _, _ => false
  | .selA k a _ => match acc[k]?, acc[a]? with
    | some cond, some x => decide (cond.upper ≤ 0) && dSubset c x
    | _, _ => false
  | .selB k _ b => match acc[k]?, acc[b]? with
    | some cond, some y => !decide (cond.upper ≤ 0) && decide (0 < cond.lower) && dSubset c y
    | _, _ => false

/-- Check every node of a program in order. -/
def runI (box : Nat → BoxEntry) : List DBounds → List IOp → List DBounds → Bool
  | acc, op :: ops, c :: cs => op.check box acc c && runI box (c :: acc) ops cs
  | _, [], [] => true
  | _, _, _ => false

/-! ## The bridge to the `Expr`-keyed checker -/

/-- The cache returns, for each earlier node expression, the bounds stored for that node. -/
def CacheAgrees (cache : DyadicRangeCache) (es : List Expr) (acc : List DBounds) : Prop :=
  es.length = acc.length ∧ ∀ i, i < es.length → cache (es.getD i exprZero) = acc[i]?

theorem IOp.shallow_eq (box : Nat → BoxEntry) (cache : DyadicRangeCache) (es : List Expr)
    (acc : List DBounds) (c : DBounds) (op : IOp) (hag : CacheAgrees cache es acc)
    (hok : op.ok es = true) (hchk : op.check box acc c = true) :
    (op.expr es).dyadicShallow box cache c = some c := by
  have look := hag.2
  cases op with
  | var n => simp [IOp.expr, IOp.check, Expr.dyadicShallow, acceptDyadic] at hchk ⊢; exact hchk
  | lit x => simp [IOp.expr, IOp.check, Expr.dyadicShallow, acceptDyadic] at hchk ⊢; exact hchk
  | neg a =>
    simp only [IOp.ok, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> simp_all [acceptDyadic]
  | add a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok.1, look b hok.2]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> cases h' : acc[b]? <;> simp_all [acceptDyadic]
  | sub a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok.1, look b hok.2]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> cases h' : acc[b]? <;> simp_all [acceptDyadic]
  | mul a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨ha, hb⟩, hne⟩ := hok
    simp only [IOp.expr, Expr.dyadicShallow, look a ha, if_neg hne, look b hb]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> cases h' : acc[b]? <;> simp_all [acceptDyadic]
  | sq a =>
    simp only [IOp.ok, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok, if_true]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> simp_all [acceptDyadic]
  | inv a =>
    simp only [IOp.ok, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> simp_all [acceptDyadic]
  | div a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok.1, look b hok.2]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> cases h' : acc[b]? <;> simp_all [acceptDyadic]
  | sqrt a =>
    simp only [IOp.ok, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look a hok]
    simp only [IOp.check] at hchk
    cases h : acc[a]? <;> simp_all [acceptDyadic]
  | nonneg k =>
    simp only [IOp.ok, decide_eq_true_eq] at hok
    simp only [IOp.expr, Expr.dyadicShallow, look k hok, and_self, if_true]
    simp only [IOp.check] at hchk
    cases h : acc[k]? <;> simp_all [acceptDyadic]
  | sel k a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨⟨hk, ha⟩, hb⟩, hne⟩ := hok
    simp only [IOp.expr, Expr.dyadicShallow, look k hk, if_neg hne, look a ha, look b hb]
    simp only [IOp.check] at hchk
    cases h : acc[k]? <;> cases h' : acc[a]? <;> cases h'' : acc[b]? <;> simp_all
    split_ifs at hchk ⊢ <;> simp_all [acceptDyadic]
  | selA k a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨hk, ha⟩, hne⟩ := hok
    simp only [IOp.expr, Expr.dyadicShallow, look k hk, if_neg hne, look a ha]
    simp only [IOp.check] at hchk
    cases h : acc[k]? <;> cases h' : acc[a]? <;> simp_all [acceptDyadic]
  | selB k a b =>
    simp only [IOp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hok
    obtain ⟨⟨hk, hb⟩, hne⟩ := hok
    simp only [IOp.expr, Expr.dyadicShallow, look k hk, if_neg hne, look b hb]
    simp only [IOp.check] at hchk
    cases h : acc[k]? <;> cases h' : acc[b]? <;> simp_all [acceptDyadic]

theorem runI_strict (box : Nat → BoxEntry) : ∀ (prog : List IOp) (es fin : List Expr)
    (acc bounds : List DBounds) (cache : DyadicRangeCache),
    shapeExprs es prog = some fin → CacheAgrees cache es acc → runI box acc prog bounds = true →
    CacheAgrees (evalDyadicRangeWitnessStrict box (buildWitness es prog bounds) cache) fin
      (bounds.reverse ++ acc)
  | [], es, fin, acc, bounds, cache, hs, hag, hr => by
    cases bounds with
    | cons c cs => simp [runI] at hr
    | nil =>
      simp only [shapeExprs, Option.some.injEq] at hs
      subst hs
      simpa [buildWitness, evalDyadicRangeWitnessStrict] using hag
  | op :: ops, es, fin, acc, bounds, cache, hs, hag, hr => by
    cases bounds with
    | nil => simp [runI] at hr
    | cons c cs =>
      simp only [runI, Bool.and_eq_true] at hr
      simp only [shapeExprs] at hs
      split_ifs at hs with hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨hok, hfresh⟩ := hcond
      have hsh := IOp.shallow_eq box cache es acc c op hag hok hr.1
      simp only [buildWitness, evalDyadicRangeWitnessStrict, hsh]
      have hag' : CacheAgrees (fun q => if q = op.expr es then some c else cache q)
          (op.expr es :: es) (c :: acc) := by
        refine ⟨by simp [hag.1], ?_⟩
        intro i hi
        cases i with
        | zero => simp
        | succ i =>
          have hi' : i < es.length := by simpa using hi
          have hmem : es.getD i exprZero ∈ es := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            exact List.getElem_mem hi'
          have hne : es.getD i exprZero ≠ op.expr es := by
            intro h; rw [h] at hmem
            have hc : es.contains (op.expr es) = true := List.elem_eq_true_of_mem hmem
            rw [hfresh] at hc; exact Bool.false_ne_true hc
          simp only [List.getD_cons_succ, List.getElem?_cons_succ]
          rw [if_neg hne]
          exact hag.2 i hi'
      have := runI_strict box ops (op.expr es :: es) fin (c :: acc) cs _ hs hag' hr.2
      simpa [List.reverse_cons, List.append_assoc] using this

/-- `true` when node `i` of the program (counted from the last node, `0` = last) is `t`. -/
def shapeOutB (prog : List IOp) (i : Nat) (t : Expr) : Bool :=
  match shapeExprs [] prog with
  | some fin => decide (i < fin.length) && decide (fin.getD i exprZero = t)
  | none => false

theorem indexed_check (box : Nat → BoxEntry) (prog : List IOp) (bounds : List DBounds)
    (i : Nat) (t : Expr) (hs : shapeOutB prog i t = true) (hr : runI box [] prog bounds = true) :
    checkDyadicRangeWitnessD box (buildWitness [] prog bounds) t = bounds.reverse[i]? := by
  unfold shapeOutB at hs
  cases hfin : shapeExprs [] prog with
  | none => simp [hfin] at hs
  | some fin =>
    simp only [hfin, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hi, ht⟩ := hs
    have hag := runI_strict box prog [] fin [] bounds (fun _ => none) hfin
      ⟨rfl, fun i hi => by simp at hi⟩ hr
    have := hag.2 i hi
    rw [ht] at this
    simpa [checkDyadicRangeWitnessD] using this

/-! ## Packed bounds

Elaborating a list of `⟨lo, hi⟩` literals costs about 1 ms per entry; a leaf has about a
hundred. A generated leaf instead writes all its bounds as one natural literal, unpacked in
the kernel with accelerated `Nat` division: slot `2i` and `2i+1` of base `2^96` hold the
zigzag codes of the lower and upper bound of node `i`. -/

/-- Zigzag decoding: `2m ↦ m`, `2m+1 ↦ -(m+1)`. -/
def zigzag (n : Nat) : Int := if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- The slot base `2^96` of packed bounds. -/
def packBase : Nat := nat_lit 79228162514264337593543950336

def unpackBounds : Nat → Nat → List DBounds
  | 0, _ => []
  | k + 1, n => ⟨zigzag (n % packBase), zigzag (n / packBase % packBase)⟩ ::
      unpackBounds k (n / packBase / packBase)

/-! ## Certified shapes and indexed witnesses -/

/-- A program whose node `out` (counted from the last node) is the expression `t`. The
validity field is decided once per shape; leaves only carry the shape's name. -/
structure IShape (t : Expr) where
  prog : List IOp
  out : Nat
  valid : shapeOutB prog out t = true

/-- A shape with its three outputs at the half-vector components. -/
structure IHalfShape where
  prog : List IOp
  out : Fin 3 → Nat
  valid : ∀ k, shapeOutB prog (out k) (albedoHalfExpr k) = true

structure IWit (t : Expr) where
  shape : IShape t
  bounds : List DBounds

def IWit.toDyadic {t : Expr} (w : IWit t) : DyadicExpressionWitness :=
  buildWitness [] w.shape.prog w.bounds

def IWit.range {t : Expr} (box : Nat → BoxEntry) (w : IWit t) : Option DBounds :=
  if runI box [] w.shape.prog w.bounds then w.bounds.reverse[w.shape.out]? else none

theorem IWit.range_sound {t : Expr} (box : Nat → BoxEntry) (w : IWit t) (x : DBounds)
    (h : w.range box = some x) : checkDyadicRangeWitnessD box w.toDyadic t = some x := by
  unfold IWit.range at h
  split_ifs at h with hr
  rw [IWit.toDyadic, indexed_check box _ _ _ t w.shape.valid hr, h]

structure IHalf where
  shape : IHalfShape
  bounds : List DBounds

def IHalf.toDyadic (h : IHalf) : DyadicExpressionWitness := buildWitness [] h.shape.prog h.bounds

/-- Reflection and transmission targets of the anisotropic and isotropic-loss branches. -/
abbrev fresnelT : Expr := anisotropicFresnelExpr.substitute albedoPreparedScalarExpr
abbrev anisoR : Expr := (anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr
abbrev anisoT : Expr := (anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr
abbrev isoR : Expr := (isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr
abbrev isoT : Expr := isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr

/-- An indexed albedo range witness; `rexpr` and `texpr` are the reflection and transmission
targets of the branch it is checked on. -/
structure IndexedAlbedoWitness (rexpr texpr : Expr) where
  sine : IntegralBounds
  cosine : IntegralBounds
  half : IHalf
  fresnel : Option (IWit fresnelT)
  reflection : Option (IWit rexpr)
  transmission : Option (IWit texpr)

def IndexedAlbedoWitness.toDyadic {rexpr texpr : Expr} (w : IndexedAlbedoWitness rexpr texpr) :
    DyadicAlbedoRangeWitness :=
  ⟨w.sine, w.cosine, fun _ => w.half.toDyadic, w.fresnel.map IWit.toDyadic,
    w.reflection.map IWit.toDyadic, w.transmission.map IWit.toDyadic⟩

/-! ## Fast wrappers, each implying its dyadic counterpart -/

def fastAlbedoHalf (params : RationalAlbedoParameters) (sine cosine : IntegralBounds) (c d : Rat)
    (h : IHalf) : Option (Fin 3 → DBounds) :=
  if runI (dyadicGeometryBox params sine cosine c d) [] h.shape.prog h.bounds then
    match h.bounds.reverse[h.shape.out 0]?, h.bounds.reverse[h.shape.out 1]?,
        h.bounds.reverse[h.shape.out 2]? with
    | some x, some y, some z => some ![x, y, z]
    | _, _, _ => none
  else none

theorem fastAlbedoHalf_sound (params : RationalAlbedoParameters) (sine cosine : IntegralBounds)
    (c d : Rat) (h : IHalf) (v : Fin 3 → DBounds) (hv : fastAlbedoHalf params sine cosine c d h = some v) :
    checkDyadicAlbedoHalf params sine cosine c d (fun _ => h.toDyadic) = some v := by
  unfold fastAlbedoHalf at hv
  split_ifs at hv with hr
  unfold checkDyadicAlbedoHalf
  simp only [IHalf.toDyadic, indexed_check _ _ _ _ _ (h.shape.valid _) hr]
  exact hv

def fastOptionalUnitRange {t : Expr} (box : Nat → BoxEntry) (code : Option (IWit t)) :
    Option IntegralBounds :=
  match code with
  | none => some ⟨0,1⟩
  | some w =>
    match w.range box with
    | none => none
    | some r => some (r.toQ.intersect ⟨0,1⟩)

theorem fastOptionalUnitRange_sound {t : Expr} (box : Nat → BoxEntry) (code : Option (IWit t))
    (x : IntegralBounds) (h : fastOptionalUnitRange box code = some x) :
    checkDyadicOptionalUnitRange box (code.map IWit.toDyadic) t = some x := by
  cases code with
  | none => exact h
  | some w =>
    simp only [fastOptionalUnitRange] at h
    cases hr : w.range box with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      simp [checkDyadicOptionalUnitRange, IWit.range_sound box w r hr, h]

def fastStageRange {rexpr texpr : Expr} (params : RationalAlbedoParameters)
    (w : IndexedAlbedoWitness rexpr texpr) (half : Fin 3 → DBounds) : Option IntegralBounds :=
  let box := dyadicStageBox params half
  match fastOptionalUnitRange box w.fresnel, fastOptionalUnitRange box w.reflection,
      fastOptionalUnitRange box w.transmission with
  | some f, some r, some t =>
    some (rationalConvexBounds (f.intersect ⟨albedoParameterFresnelFloor params,1⟩) r t)
  | _, _, _ => none

theorem fastStageRange_sound {rexpr texpr : Expr} (params : RationalAlbedoParameters)
    (w : IndexedAlbedoWitness rexpr texpr) (half : Fin 3 → DBounds) (x : IntegralBounds)
    (h : fastStageRange params w half = some x) :
    dyadicStageRange params w.toDyadic half rexpr texpr = some x := by
  unfold fastStageRange at h
  cases hf : fastOptionalUnitRange (dyadicStageBox params half) w.fresnel <;>
  cases hr : fastOptionalUnitRange (dyadicStageBox params half) w.reflection <;>
  cases ht : fastOptionalUnitRange (dyadicStageBox params half) w.transmission <;>
  simp only [hf, hr, ht, reduceCtorEq] at h
  simp only [dyadicStageRange, checkDyadicFresnelRange, IndexedAlbedoWitness.toDyadic,
    fastOptionalUnitRange_sound _ _ _ hf, fastOptionalUnitRange_sound _ _ _ hr,
    fastOptionalUnitRange_sound _ _ _ ht]
  exact h

def fastAlbedoRange {rexpr texpr : Expr} (params : RationalAlbedoParameters) (a b c d : Rat)
    (w : IndexedAlbedoWitness rexpr texpr) : Option IntegralBounds :=
  if checkRationalAzimuth a b w.sine w.cosine then
    match fastAlbedoHalf params w.sine w.cosine c d w.half with
    | none => none
    | some half => fastStageRange params w half
  else none

theorem fastAlbedoRange_sound {rexpr texpr : Expr} (params : RationalAlbedoParameters)
    (a b c d : Rat) (w : IndexedAlbedoWitness rexpr texpr) (x : IntegralBounds)
    (h : fastAlbedoRange params a b c d w = some x) :
    (if checkRationalAzimuth a b w.toDyadic.sine w.toDyadic.cosine then
      match checkDyadicAlbedoHalf params w.toDyadic.sine w.toDyadic.cosine c d w.toDyadic.half with
      | none => none
      | some half => dyadicStageRange params w.toDyadic half rexpr texpr
    else none) = some x := by
  unfold fastAlbedoRange at h
  by_cases haz : checkRationalAzimuth a b w.sine w.cosine = true
  swap
  · rw [if_neg haz] at h; exact absurd h (by simp)
  rw [if_pos haz] at h
  rw [if_pos (show checkRationalAzimuth a b w.toDyadic.sine w.toDyadic.cosine = true from haz)]
  cases hh : fastAlbedoHalf params w.sine w.cosine c d w.half with
  | none => simp [hh] at h
  | some half =>
    simp only [hh] at h
    have h2 := fastAlbedoHalf_sound _ _ _ _ _ _ _ hh
    simp only [IndexedAlbedoWitness.toDyadic] at h2 ⊢
    rw [h2]
    exact fastStageRange_sound params w half x h

def fastLeafCore {rexpr texpr : Expr} (params : RationalAlbedoParameters)
    (w : IndexedAlbedoWitness rexpr texpr) (a b c d : Rat) : Option UvPartitionBounds :=
  if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    match fastAlbedoRange params a b c d w with
    | none => none
    | some range => some ⟨range,rectangleRangeIntegral range a b c d⟩
  else none

/-- Leaf on the anisotropic branch (`dyadicAlbedoLeaf`). For an isotropic certificate it applies
only where the isotropic leaf falls back to that branch. -/
def fastAnisoLeaf (params : RationalAlbedoParameters) (isotropic : Bool)
    (w : IndexedAlbedoWitness anisoR anisoT) (a b c d : Rat) : Option UvPartitionBounds :=
  if isotropic ∧ ((params 0).upper ≤ 1 ∧ d < 1) then none else fastLeafCore params w a b c d

/-- Leaf on the isotropic-loss branch of `dyadicIsotropicAlbedoLeaf`. -/
def fastIsoLeaf (params : RationalAlbedoParameters) (w : IndexedAlbedoWitness isoR isoT)
    (a b c d : Rat) : Option UvPartitionBounds :=
  if (params 0).upper ≤ 1 ∧ d < 1 then fastLeafCore params w a b c d else none

theorem fastAnisoLeaf_sound (params : RationalAlbedoParameters) (isotropic : Bool)
    (w : IndexedAlbedoWitness anisoR anisoT) (a b c d : Rat) (x : UvPartitionBounds)
    (h : fastAnisoLeaf params isotropic w a b c d = some x) :
    dyadicNumericalAlbedoLeaf params isotropic (some w.toDyadic) a b c d = some x := by
  unfold fastAnisoLeaf at h
  split_ifs at h with hiso
  have core : dyadicAlbedoLeaf params (some w.toDyadic) a b c d = some x := by
    unfold fastLeafCore at h
    unfold dyadicAlbedoLeaf
    split_ifs at h ⊢ with hg
    cases hr : fastAlbedoRange params a b c d w with
    | none => simp [hr] at h
    | some range =>
      simp only [hr] at h
      have hs := fastAlbedoRange_sound params a b c d w range hr
      have hc : checkDyadicAlbedoRange params a b c d w.toDyadic = some range := hs
      simp only [hc]
      exact h
  cases isotropic with
  | false => exact core
  | true =>
    simp only [dyadicNumericalAlbedoLeaf, if_true, dyadicIsotropicAlbedoLeaf]
    rw [if_neg (by simpa using hiso)]
    exact core

theorem fastIsoLeaf_sound (params : RationalAlbedoParameters) (w : IndexedAlbedoWitness isoR isoT)
    (a b c d : Rat) (x : UvPartitionBounds) (h : fastIsoLeaf params w a b c d = some x) :
    dyadicNumericalAlbedoLeaf params true (some w.toDyadic) a b c d = some x := by
  unfold fastIsoLeaf at h
  split_ifs at h with h1
  unfold fastLeafCore at h
  simp only [dyadicNumericalAlbedoLeaf, if_true, dyadicIsotropicAlbedoLeaf, if_pos h1]
  split_ifs at h ⊢ with hg
  cases hr : fastAlbedoRange params a b c d w with
  | none => simp [hr] at h
  | some range =>
    simp only [hr] at h
    have hs := fastAlbedoRange_sound params a b c d w range hr
    have hc : checkDyadicIsotropicAlbedoRange params a b c d w.toDyadic = some range := by
      unfold checkDyadicIsotropicAlbedoRange; rw [if_pos h1]; exact hs
    simp only [hc]
    exact h

/-- An isotropic-branch leaf checked by the indexed checker, as a cached leaf. -/
def ValidatedAlbedoLeaf.ofIndexedIso {params : RationalAlbedoParameters}
    (w : IndexedAlbedoWitness isoR isoT) (a b c d : Rat) (bounds : UvPartitionBounds)
    (h : fastIsoLeaf params w a b c d = some bounds) : ValidatedAlbedoLeaf params true :=
  .ofDyadic w.toDyadic a b c d bounds (fastIsoLeaf_sound params w a b c d bounds h)

/-- An anisotropic-branch leaf checked by the indexed checker, as a cached leaf. -/
def ValidatedAlbedoLeaf.ofIndexedAniso {params : RationalAlbedoParameters} {isotropic : Bool}
    (w : IndexedAlbedoWitness anisoR anisoT) (a b c d : Rat) (bounds : UvPartitionBounds)
    (h : fastAnisoLeaf params isotropic w a b c d = some bounds) :
    ValidatedAlbedoLeaf params isotropic :=
  .ofDyadic w.toDyadic a b c d bounds (fastAnisoLeaf_sound params isotropic w a b c d bounds h)

end MtlxSpec.Certified
