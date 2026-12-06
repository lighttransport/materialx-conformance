import MtlxSpec
import Gen.Inc

/-! Name and value-string vectors. -/
namespace Gen.ValueVec
open MtlxSpec Gen

def names : List String :=
  ["a", "A", "_", "_a1", "a_b_c", "node1", "Node_1", "x9", "ND_add_float", "",
   "1abc", "9", "a b", "a-b", "a.b", "a:b", "ns:name", ":a", "a:", "é", "a/b", "a\tb",
   "__", "a1b2c3", "0", "_0", "a$", "a,b", "UPPER", "camelCase"]

def nameRows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for n in names do
    out := out ++ row "MTLX_NAME" [toString id, cstr n,
      bit (validNameChars n.toList), bit (refValidNameChars n.toList)]
    id := id + 1
  return out

def ratStr (q : ℚ) : String := s!"{q.num}/{q.den}"

/-- Kind tag and canonical payload of a parsed value. -/
def canon : Val → String × String
  | .int i => ("int", toString i)
  | .bool b => ("bool", if b then "true" else "false")
  | .num q => ("num", ratStr q)
  | .agg xs => ("agg", ",".intercalate (xs.map ratStr))
  | .str s => ("str", String.ofList s)
  | .ints l => ("ints", ",".intercalate (l.map toString))
  | .nums l => ("nums", ",".intercalate (l.map ratStr))
  | .strs l => ("strs", "\x1f".intercalate (l.map String.ofList))

def cases : List (String × String) :=
  [("integer", "1"), ("integer", "-7"), ("integer", "+12"), ("integer", " 3 "), ("integer", "0"),
   ("integer", ""), ("integer", "1.0"), ("integer", "1e3"), ("integer", "abc"), ("integer", "--1"),
   ("integer", "2147483647"), ("integer", "-2147483648"), ("integer", "007"),
   ("boolean", "true"), ("boolean", "false"), ("boolean", "True"), ("boolean", "1"),
   ("boolean", "0"), ("boolean", " true"), ("boolean", ""),
   ("float", "1.0"), ("float", "1"), ("float", "-0.5"), ("float", ".5"), ("float", "5."),
   ("float", "1e3"), ("float", "1E-2"), ("float", "+2.5e+1"), ("float", "0.000000001"),
   ("float", "1609.34"), ("float", "57.295779513"), ("float", " 0.25 "), ("float", ""),
   ("float", "."), ("float", "e5"), ("float", "1e"), ("float", "1.0f"), ("float", "1,0"),
   ("float", "0x10"), ("float", "1.2.3"), ("float", "- 1"), ("float", "abc"),
   ("color3", "0.1,0.2,0.3"), ("color3", "0.1, 0.2, 0.3"), ("color3", " 1 ,0, 0.5 "),
   ("color3", "1,2"), ("color3", "1,2,3,4"), ("color3", "1 2 3"), ("color3", "1,,2,3"),
   ("color3", "1,2,3,"), ("color3", ""), ("color3", "a,b,c"),
   ("color4", "0.1,0.2,0.3,1.0"), ("color4", "1,2,3"),
   ("vector2", "0.234,0.885"), ("vector2", "1"),
   ("vector3", "-0.13,12.883,91.7"), ("vector4", "-0.13,12.883,91.7,1.0"),
   ("matrix33", "1,0,0, 0,1,0, 0,0,1"), ("matrix33", "1,0,0,0,1,0,0,0"),
   ("matrix44", "1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1"),
   ("matrix44", "2,0,0,0, 0,2,0,0, 0,0,2,0, 1,2,3,1"),
   ("string", "some text"), ("string", ""), ("string", " padded "), ("string", "a,b"),
   ("filename", "diffuse/color01.tif"), ("filename", "cms:asset.<UDIM>.tif?ver=current"),
   ("integerarray", "1,2,3,4,5"), ("integerarray", ""), ("integerarray", "1, 2 ,3"),
   ("integerarray", "1,,2"), ("integerarray", "1,a"),
   ("floatarray", "1.0, 2.2, 3.3, 4.4, 5.5"), ("floatarray", ""), ("floatarray", "1"),
   ("color3array", ".1,.2,.3, .2,.3,.4, .3,.4,.5"), ("color3array", "1,2,3,4"),
   ("color4array", ".1,.2,.3,1, .2,.3,.4,.98, .3,.4,.5,.9"),
   ("vector2array", "0,.1, .4,.5, .9,1.0"), ("vector2array", "1,2,3"),
   ("vector3array", "-0.2,0.11,0.74, 5.1,-0.31,4.62"),
   ("vector4array", "-0.2,0.11,0.74,1, 5.1,-0.31,4.62,1"),
   ("stringarray", "hello, there, world"), ("stringarray", ""), ("stringarray", "one"),
   ("stringarray", "a\\,b, c"), ("stringarray", "a\\;b"), ("stringarray", "a\\\\, b"),
   ("stringarray", " x , y "), ("stringarray", "a,,b")]

def valueRows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for (ty, text) in cases do
    let r := parseValue (Ty.ofString ty) text.toList
    let (kind, payload) := match r with
      | some v => canon v
      | none => ("none", "")
    out := out ++ row "MTLX_VALUE" [toString id, cstr ty, cstr text, bit r.isSome,
      cstr kind, cstr payload]
    id := id + 1
  return out

def defaultRows : String := Id.run do
  let mut out := ""
  for (name, ty) in Ty.builtins do
    let (kind, payload) := match defaultValue ty with
      | some v => canon v
      | none => ("none", "")
    out := out ++ row "MTLX_DEFAULT" [cstr name, cstr kind, cstr payload]
  return out

def files : List (String × String) :=
  [("mtlx-name.inc", header "Gen.Vectors.Value" ++
      "// MTLX_NAME(id, text, spec_valid, reference_valid)\n" ++ nameRows),
   ("mtlx-value.inc", header "Gen.Vectors.Value" ++
      "// MTLX_VALUE(id, type, text, ok, kind, payload)\n" ++
      "//   payload: exact rationals num/den for float channels; strs joined by \\037\n" ++
      valueRows ++
      "// MTLX_DEFAULT(type, kind, payload)\n" ++ defaultRows)]

end Gen.ValueVec
