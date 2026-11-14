import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic
import MtlxSpec.Name

/-!
# MaterialX data types and value strings

SPEC: MaterialX.Specification.md L134-235 (MaterialX Data Types), L324 (stringarray escapes),
L623 (default input values)

Numeric payloads are exact rationals: a decimal literal denotes exactly one rational, and the
binary32 rounding an implementation applies afterwards is outside this model.
-/
namespace MtlxSpec

/-- SPEC: MaterialX.Specification.md L138-154 (Base Types, Array Types). `custom` covers
typedef'd types such as `surfaceshader` and `BSDF` (L239-299). -/
inductive Ty
  | integer | boolean | float
  | color3 | color4
  | vector2 | vector3 | vector4
  | matrix33 | matrix44 | string | filename
  | integerarray | floatarray
  | color3array | color4array
  | vector2array | vector3array | vector4array
  | stringarray
  | custom (name : String)
  deriving DecidableEq, Repr

def Ty.builtins : List (String × Ty) :=
  [("integer", .integer), ("boolean", .boolean), ("float", .float),
   ("color3", .color3), ("color4", .color4),
   ("vector2", .vector2), ("vector3", .vector3), ("vector4", .vector4),
   ("matrix33", .matrix33), ("matrix44", .matrix44), ("string", .string), ("filename", .filename),
   ("integerarray", .integerarray), ("floatarray", .floatarray),
   ("color3array", .color3array), ("color4array", .color4array),
   ("vector2array", .vector2array), ("vector3array", .vector3array),
   ("vector4array", .vector4array), ("stringarray", .stringarray)]

def Ty.ofString (s : String) : Ty := (Ty.builtins.lookup s).getD (.custom s)

def Ty.toString : Ty → String
  | .integer => "integer" | .boolean => "boolean" | .float => "float"
  | .color3 => "color3" | .color4 => "color4"
  | .vector2 => "vector2" | .vector3 => "vector3" | .vector4 => "vector4"
  | .matrix33 => "matrix33" | .matrix44 => "matrix44" | .string => "string"
  | .filename => "filename"
  | .integerarray => "integerarray" | .floatarray => "floatarray"
  | .color3array => "color3array" | .color4array => "color4array"
  | .vector2array => "vector2array" | .vector3array => "vector3array"
  | .vector4array => "vector4array" | .stringarray => "stringarray"
  | .custom n => n

def Ty.isBuiltin : Ty → Bool
  | .custom _ => false
  | _ => true

/-- SPEC: MaterialX.Specification.md L263
CLAIM: "Cannot be the same as a built-in MaterialX type" (L263) -/
theorem Ty.ofString_toString_builtin (t : Ty) (h : t.isBuiltin = true) :
    Ty.ofString t.toString = t := by
  cases t <;> first | rfl | simp [Ty.isBuiltin] at h

/-- Number of float channels of a fixed-size aggregate type. -/
def Ty.arity : Ty → Option Nat
  | .color3 | .vector3 => some 3
  | .color4 | .vector4 => some 4
  | .vector2 => some 2
  | .matrix33 => some 9
  | .matrix44 => some 16
  | _ => none

/-- Channel stride of float-aggregate array types. -/
def Ty.arrayStride : Ty → Option Nat
  | .floatarray => some 1
  | .vector2array => some 2
  | .color3array | .vector3array => some 3
  | .color4array | .vector4array => some 4
  | _ => none

/-- SPEC: MaterialX.Specification.md L224. A typed value. Aggregates and float arrays are flat
channel lists ("simply a 1D list of channel values in order"). -/
inductive Val
  | int (i : Int)
  | bool (b : Bool)
  | num (q : ℚ)
  | agg (xs : List ℚ)
  | str (s : List Char)
  | ints (l : List Int)
  | nums (l : List ℚ)
  | strs (l : List (List Char))
  deriving DecidableEq, Repr

def Val.hasType : Val → Ty → Bool
  | .int _, .integer => true
  | .bool _, .boolean => true
  | .num _, .float => true
  | .agg xs, t => t.arity == some xs.length
  | .str _, .string => true
  | .str _, .filename => true
  -- typedef'd (custom) types carry opaque authored text; no structure is modeled for them
  | .str _, .custom _ => true
  | .ints _, .integerarray => true
  | .nums l, t => match t.arrayStride with
      | some k => l.length % k == 0
      | none => false
  | .strs _, .stringarray => true
  | _, _ => false

/-- Default value of each type; a custom (typedef'd) type defaults to empty opaque text. -/
def Ty.defaultVal : Ty → Option Val
  | .integer => some (.int 0)
  | .boolean => some (.bool false)
  | .float => some (.num 0)
  | .color3 => some (.agg [0, 0, 0])
  | .color4 => some (.agg [0, 0, 0, 0])
  | .vector2 => some (.agg [0, 0])
  | .vector3 => some (.agg [0, 0, 0])
  | .vector4 => some (.agg [0, 0, 0, 0])
  | .matrix33 => some (.agg [1, 0, 0, 0, 1, 0, 0, 0, 1])
  | .matrix44 => some (.agg [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1])
  | .string => some (.str [])
  | .filename => some (.str [])
  | .integerarray => some (.ints [])
  | .floatarray => some (.nums [])
  | .color3array => some (.nums [])
  | .color4array => some (.nums [])
  | .vector2array => some (.nums [])
  | .vector3array => some (.nums [])
  | .vector4array => some (.nums [])
  | .stringarray => some (.strs [])
  | .custom _ => some (.str [])

/-- Every default has its type. -/
theorem Ty.defaultVal_typed (ty : Ty) (d : Val) (h : ty.defaultVal = some d) :
    d.hasType ty = true := by
  cases ty <;> simp [Ty.defaultVal] at h <;> subst h <;>
    simp [Val.hasType, Ty.arity, Ty.arrayStride]

/-! ## Lexical layer -/

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimLeft (cs : List Char) : List Char := cs.dropWhile isSpace
def trim (cs : List Char) : List Char := (trimLeft (trimLeft cs).reverse).reverse

def digitVal (c : Char) : Nat := c.toNat - 48
def natOfDigits (cs : List Char) : Nat := cs.foldl (fun a c => a * 10 + digitVal c) 0

def parseNat (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all Char.isDigit = true then some (natOfDigits cs) else none

def stripSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

def applySign (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- Integer literal: optional sign, one or more decimal digits.
SPEC: MaterialX.Specification.md L159-164
SPEC-ISSUE: LEAN-001 — numeric literal syntax is given only by example. -/
def parseInt (cs : List Char) : Option Int :=
  (parseNat (stripSign cs).2).map (applySign (stripSign cs).1)

/-- A decimal literal `m × 10^e`. -/
structure Dec where
  m : Int
  e : Int
  deriving DecidableEq, Repr

def Dec.toRat (d : Dec) : ℚ :=
  if 0 ≤ d.e then d.m * (10 : ℚ) ^ d.e.toNat else d.m / (10 : ℚ) ^ (-d.e).toNat

def isExpMark (c : Char) : Bool := c == 'e' || c == 'E'

/-- Float literal: `[+-]? digits? ('.' digits?)? ([eE] [+-]? digits)?` with at least one mantissa
digit; the whole token must be consumed.
SPEC: MaterialX.Specification.md L159-164
SPEC-ISSUE: LEAN-001 — numeric literal syntax is given only by example. -/
def parseDec (cs : List Char) : Option Dec :=
  let (neg, body) := stripSign cs
  let mant := body.takeWhile (fun c => !isExpMark c)
  let expPart := body.dropWhile (fun c => !isExpMark c)
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  if (ip ++ fp) ≠ [] ∧ (ip ++ fp).all Char.isDigit = true then
    let m := applySign neg (natOfDigits (ip ++ fp))
    match expPart with
    | [] => some ⟨m, -(fp.length : Int)⟩
    | _ :: ex => (parseInt ex).map fun x => ⟨m, x - fp.length⟩
  else none

def parseFloat (cs : List Char) : Option ℚ := (parseDec cs).map Dec.toRat

/-- Split on a separator character, keeping empty fields. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitOn sep cs
    else match splitOn sep cs with
      | [] => [[c]]
      | f :: fs => (c :: f) :: fs

/-- SPEC: MaterialX.Specification.md L177
CLAIM: "separated by commas (with or without whitespace)" (L177)
Strict reading: fields are comma-separated, each trimmed, none empty. -/
def fields (cs : List Char) : List (List Char) := (splitOn ',' cs).map trim

/-- Model of the reference `splitString(value, ", ")`: both comma and space separate, and empty
tokens are dropped.
SPEC-ISSUE: LEAN-002 — the reference accepts whitespace-only separators and repeated commas. -/
def refTokens (cs : List Char) : List (List Char) :=
  ((splitOn ',' (cs.map fun c => if c == ' ' then ',' else c))).filter (· ≠ [])

def parseAll {α} (f : List Char → Option α) : List (List Char) → Option (List α)
  | [] => some []
  | t :: ts => do
    let a ← f t
    let as ← parseAll f ts
    pure (a :: as)

/-- An array value string: "any number of values (including zero)" (L224). The empty or
all-whitespace string denotes the empty array. -/
def arrayFields (cs : List Char) : List (List Char) :=
  if trim cs = [] then [] else fields cs

/-- SPEC: MaterialX.Specification.md L324
CLAIM: "a comma or semicolon preceded by a backslash is interpreted as a regular comma or semicolon rather than as a separator, and two backslashes are interpreted as a single backslash" (L324)
Returns raw (untrimmed) members.
SPEC-ISSUE: LEAN-005 — the reference stringarray parser does not implement the escapes. -/
def splitStrArrayAux : List Char → List Char → List (List Char)
  | acc, [] => [acc.reverse]
  | acc, '\\' :: ',' :: cs => splitStrArrayAux (',' :: acc) cs
  | acc, '\\' :: ';' :: cs => splitStrArrayAux (';' :: acc) cs
  | acc, '\\' :: '\\' :: cs => splitStrArrayAux ('\\' :: acc) cs
  | acc, ',' :: cs => acc.reverse :: splitStrArrayAux [] cs
  | acc, c :: cs => splitStrArrayAux (c :: acc) cs

/-- SPEC: MaterialX.Specification.md L224
CLAIM: "any leading and trailing whitespace characters in them is ignored" (L224) -/
def parseStrArray (cs : List Char) : List (List Char) :=
  if trim cs = [] then [] else (splitStrArrayAux [] cs).map trim

/-- Reference stringarray parsing: split on ',', drop empty tokens, trim spaces. -/
def refParseStrArray (cs : List Char) : List (List Char) :=
  ((splitOn ',' cs).filter (· ≠ [])).map trim

/-- SPEC: MaterialX.Specification.md L157-235. Parse the `value` attribute string of an element of
type `t`. Custom types carry no parseable value here (struct initialisers are out of scope). -/
def parseValue (t : Ty) (cs : List Char) : Option Val :=
  match t with
  | .integer => (parseInt (trim cs)).map .int
  | .boolean => if cs = "true".toList then some (.bool true)
                else if cs = "false".toList then some (.bool false) else none
  | .float => (parseFloat (trim cs)).map .num
  | .string | .filename => some (.str cs)
  | .integerarray => (parseAll parseInt (arrayFields cs)).map .ints
  | .stringarray => some (.strs (parseStrArray cs))
  | .custom _ => none
  | t =>
    match t.arity, t.arrayStride with
    | some n, _ =>
      (parseAll parseFloat (fields cs)).bind fun xs =>
        if xs.length = n then some (.agg xs) else none
    | none, some k =>
      (parseAll parseFloat (arrayFields cs)).bind fun xs =>
        if xs.length % k = 0 then some (.nums xs) else none
    | none, none => none

def identity (n : Nat) : List ℚ :=
  (List.range (n * n)).map fun i => if i / n = i % n then 1 else 0

/-- SPEC: MaterialX.Specification.md L623
CLAIM: "all inputs default to a value of 0 in all channels for integer, float, color and vector types" (L623)
Array defaults have no length in the specification text; the empty array is used.
SPEC-ISSUE: LEAN-004 — default array length is "appropriate" but not defined. -/
def defaultValue : Ty → Option Val
  | .integer => some (.int 0)
  | .boolean => some (.bool false)
  | .float => some (.num 0)
  | .color3 | .vector3 => some (.agg [0, 0, 0])
  | .color4 | .vector4 => some (.agg [0, 0, 0, 0])
  | .vector2 => some (.agg [0, 0])
  | .matrix33 => some (.agg (identity 3))
  | .matrix44 => some (.agg (identity 4))
  | .string | .filename => some (.str [])
  | .integerarray => some (.ints [])
  | .stringarray => some (.strs [])
  | .floatarray | .color3array | .color4array | .vector2array | .vector3array | .vector4array =>
    some (.nums [])
  | .custom _ => none

/-! ## Theorems -/

theorem defaultValue_hasType (t : Ty) (v : Val) (h : defaultValue t = some v) :
    v.hasType t = true := by
  cases t <;> simp [defaultValue] at h <;> subst h <;> decide

/-- Every successfully parsed value has the requested type. -/
theorem parseValue_hasType (t : Ty) (cs : List Char) (v : Val) (h : parseValue t cs = some v) :
    v.hasType t = true := by
  cases t <;> simp only [parseValue, Ty.arity, Ty.arrayStride] at h
  case integer => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  case boolean => split_ifs at h <;> (cases h; rfl)
  case float => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  case string => cases h; rfl
  case filename => cases h; rfl
  case integerarray => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  case stringarray => cases h; rfl
  case custom => cases h
  all_goals
    obtain ⟨xs, _, h2⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h2 with hl
    cases h2
    simp [Val.hasType, Ty.arity, Ty.arrayStride, hl]

/-- An aggregate value string has exactly as many fields as the type has channels. -/
theorem parseValue_agg_length (t : Ty) (n : Nat) (ht : t.arity = some n) (cs : List Char)
    (v : Val) (h : parseValue t cs = some v) : ∃ xs, v = .agg xs ∧ xs.length = n := by
  cases t <;> simp only [Ty.arity, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
    simp only [parseValue, Ty.arity, Ty.arrayStride] at h <;>
    (obtain ⟨xs, _, h2⟩ := Option.bind_eq_some_iff.mp h
     split_ifs at h2 with hl
     cases h2
     exact ⟨xs, rfl, hl⟩)

/-- The specification's own examples (L162-233) parse. -/
theorem spec_examples :
    parseValue .integer "1".toList = some (.int 1) ∧
    parseValue .float "1.0".toList = some (.num 1) ∧
    parseValue .boolean "true".toList = some (.bool true) ∧
    parseValue .color3 "0.1,0.2,0.3".toList = some (.agg [1/10, 2/10, 3/10]) ∧
    parseValue .vector3 "-0.13,12.883,91.7".toList = some (.agg [-13/100, 12883/1000, 917/10]) ∧
    parseValue .matrix33 "1,0,0, 0,1,0, 0,0,1".toList = some (.agg (identity 3)) ∧
    parseValue .color3array ".1,.2,.3, .2,.3,.4, .3,.4,.5".toList =
      some (.nums [1/10, 2/10, 3/10, 2/10, 3/10, 4/10, 3/10, 4/10, 5/10]) ∧
    parseValue .integerarray "1,2,3,4,5".toList = some (.ints [1, 2, 3, 4, 5]) ∧
    parseValue .stringarray "hello, there, world".toList =
      some (.strs ["hello".toList, "there".toList, "world".toList]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- LEAN-002 witness: whitespace-only separation is three reference tokens but one strict field. -/
theorem ref_accepts_space_separated :
    (refTokens "1 2 3".toList).length = 3 ∧ parseValue .color3 "1 2 3".toList = none := by
  constructor <;> decide +kernel

/-- LEAN-002 witness: repeated commas collapse in the reference. -/
theorem ref_collapses_empty_fields :
    (refTokens "1,,2,3".toList).length = 3 ∧ parseValue .color3 "1,,2,3".toList = none := by
  constructor <;> decide +kernel

/-- LEAN-005 witness: an escaped comma is one member under the specification, two in the reference. -/
theorem strarray_escape_differs :
    parseStrArray "a\\,b, c".toList = ["a,b".toList, "c".toList] ∧
    refParseStrArray "a\\,b, c".toList = ["a\\".toList, "b".toList, "c".toList] := by
  constructor <;> decide +kernel

end MtlxSpec
