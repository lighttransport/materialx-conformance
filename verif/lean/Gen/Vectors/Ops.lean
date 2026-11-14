import MtlxSpec
import Gen.Inc
import Gen.Vectors.Value

/-!
Per-node evaluation vectors. Each case is the body of a nodegraph; the expected value of one
node output is computed by resolving every node against the vendored standard library
(`materialx/1.39/libraries/stdlib/stdlib_defs.mtlx`) and evaluating with `MtlxSpec.stdNode`.
-/
namespace Gen.OpsVec
open MtlxSpec Gen

structure Case where
  body : String
  node : String := "n"
  out : String := "out"

def f1 (cat ty : String) (ins : List (String × String × String)) : Case :=
  { body := s!"<{cat} name=\"n\" type=\"{ty}\">" ++
      String.join (ins.map fun (n, t, v) => s!"<input name=\"{n}\" type=\"{t}\" value=\"{v}\"/>") ++
      s!"</{cat}>" }

def bin (cat ty a b : String) (ty2 : String := "") : Case :=
  f1 cat ty [("in1", ty, a), ("in2", if ty2 == "" then ty else ty2, b)]

def un (cat ty a : String) : Case := f1 cat ty [("in", ty, a)]

def cases : List Case :=
  [bin "add" "float" "0.25" "0.5", bin "add" "color3" "0.25,0.5,0.75" "1,2,3",
   bin "add" "vector4" "1,2,3,4" "0.5" "float", bin "add" "integer" "3" "-5",
   f1 "add" "float" [("in1", "float", "0.25")],
   bin "subtract" "float" "0.25" "0.5", bin "subtract" "vector2" "1,2" "0.25,4",
   bin "subtract" "color4" "1,2,3,4" "0.5" "float",
   bin "multiply" "float" "0.25" "0.5", bin "multiply" "color3" "0.25,0.5,0.75" "2,4,8",
   bin "multiply" "vector3" "1,2,3" "0.5" "float", f1 "multiply" "float" [("in1", "float", "3")],
   bin "multiply" "matrix33" "1,2,3,4,5,6,7,8,9" "2,0,0,0,3,0,1,0,4",
   bin "divide" "float" "0.75" "0.5", bin "divide" "color3" "1,2,3" "2,4,8",
   bin "divide" "vector2" "1,2" "4" "float",
   bin "modulo" "float" "2.75" "0.5", bin "modulo" "float" "-0.25" "1", bin "modulo" "float" "5.5" "2",
   bin "modulo" "vector3" "-1.5,2.25,7" "2" "float", bin "modulo" "float" "1" "-3",
   bin "modulo" "color3" "1.5,2.5,3.5" "1,2,3",
   un "fract" "float" "2.75", un "fract" "float" "-0.25", un "fract" "vector3" "1.5,-1.5,4",
   f1 "invert" "float" [("in", "float", "0.25")],
   f1 "invert" "color3" [("in", "color3", "0.25,0.5,2"), ("amount", "color3", "1,2,3")],
   f1 "invert" "vector3" [("in", "vector3", "0.25,0.5,2"), ("amount", "float", "0.5")],
   un "absval" "float" "-0.25", un "absval" "vector3" "-1,0,2.5",
   un "sign" "float" "-0.25", un "sign" "float" "0", un "sign" "color3" "-2,0,7",
   un "floor" "float" "2.75", un "floor" "float" "-2.25", un "floor" "vector2" "1.5,-0.5",
   { body := "<floor name=\"n\" type=\"integer\"><input name=\"in\" type=\"float\" value=\"-2.25\"/></floor>" },
   un "ceil" "float" "2.25", un "ceil" "float" "-2.75", un "ceil" "color3" "0.5,1,-1.5",
   un "round" "float" "2.25", un "round" "float" "2.75", un "round" "float" "-2.75",
   un "round" "float" "2.5", un "round" "float" "-2.5", un "round" "float" "3.5", un "round" "float" "0.5",
   un "round" "vector3" "1.25,-1.75,4",
   bin "min" "float" "0.25" "0.5", bin "min" "color3" "1,5,3" "2,4,3", bin "min" "vector3" "1,5,3" "2" "float",
   bin "max" "float" "0.25" "0.5", bin "max" "color3" "1,5,3" "2,4,3", bin "max" "vector3" "1,5,3" "2" "float",
   f1 "clamp" "float" [("in", "float", "1.5")], f1 "clamp" "float" [("in", "float", "-0.5")],
   f1 "clamp" "float" [("in", "float", "0.375"), ("low", "float", "0.5"), ("high", "float", "2")],
   f1 "clamp" "color3" [("in", "color3", "-1,0.5,3"), ("low", "color3", "0,0.75,1"), ("high", "color3", "1,1,2")],
   f1 "clamp" "vector3" [("in", "vector3", "-1,0.5,3"), ("low", "float", "0.25"), ("high", "float", "0.75")],
   f1 "mincomponent" "float" [("in", "color3", "0.5,0.25,0.75")],
   f1 "maxcomponent" "float" [("in", "vector4", "0.5,0.25,0.75,-1")],
   un "dot" "color3" "0.25,0.5,0.75",
   f1 "dotproduct" "float" [("in1", "vector3", "1,2,3"), ("in2", "vector3", "0.5,-1,2")],
   f1 "dotproduct" "float" [("in1", "vector2", "1,2"), ("in2", "vector2", "0.5,-1")],
   bin "crossproduct" "vector3" "1,0,0" "0,1,0", bin "crossproduct" "vector3" "1,2,3" "-2,0.5,4",
   un "transpose" "matrix33" "1,2,3,4,5,6,7,8,9",
   f1 "determinant" "float" [("in", "matrix33", "2,0,1, 1,3,2, 1,1,1")],
   f1 "mix" "float" [("fg", "float", "1"), ("bg", "float", "0.5"), ("mix", "float", "0.25")],
   f1 "mix" "color3" [("fg", "color3", "1,0,0.5"), ("bg", "color3", "0,1,0.25"), ("mix", "float", "0.25")],
   f1 "mix" "color3" [("fg", "color3", "1,0,0.5"), ("bg", "color3", "0,1,0.25"), ("mix", "color3", "0,1,0.5")],
   f1 "mix" "vector2" [("fg", "vector2", "1,2"), ("bg", "vector2", "3,4")],
   f1 "contrast" "float" [("in", "float", "0.75"), ("amount", "float", "2")],
   f1 "contrast" "color3" [("in", "color3", "0.25,0.5,1"), ("amount", "float", "0.5"), ("pivot", "float", "0.25")],
   f1 "remap" "float" [("in", "float", "0.25"), ("outlow", "float", "2"), ("outhigh", "float", "4")],
   f1 "remap" "float" [("in", "float", "3"), ("inlow", "float", "2"), ("inhigh", "float", "4"), ("outlow", "float", "-1"), ("outhigh", "float", "1")],
   f1 "remap" "color3" [("in", "color3", "0.25,0.5,0.75"), ("inlow", "float", "0"), ("inhigh", "float", "0.5"), ("outlow", "float", "1"), ("outhigh", "float", "2")],
   f1 "smoothstep" "float" [("in", "float", "0.25")], f1 "smoothstep" "float" [("in", "float", "-1")],
   f1 "smoothstep" "float" [("in", "float", "2")], f1 "smoothstep" "float" [("in", "float", "0.5")],
   f1 "smoothstep" "float" [("in", "float", "0.75"), ("low", "float", "0.5"), ("high", "float", "1.5")],
   f1 "smoothstep" "color3" [("in", "color3", "0.25,0.5,1.25"), ("low", "float", "0.25"), ("high", "float", "1.25")],
   f1 "luminance" "color3" [("in", "color3", "0.5,0.25,1"), ("lumacoeffs", "color3", "0.25,0.5,0.25")],
   f1 "luminance" "color4" [("in", "color4", "0.5,0.25,1,0.75"), ("lumacoeffs", "color3", "0.25,0.5,0.25")],
   f1 "saturate" "color3" [("in", "color3", "0.5,0.25,1"), ("amount", "float", "0.5"), ("lumacoeffs", "color3", "0.25,0.5,0.25")],
   f1 "saturate" "color3" [("in", "color3", "0.5,0.25,1"), ("amount", "float", "2"), ("lumacoeffs", "color3", "0.25,0.5,0.25")],
   un "premult" "color4" "0.5,0.25,1,0.5", un "unpremult" "color4" "0.25,0.125,0.5,0.5",
   un "unpremult" "color4" "0.25,0.125,0.5,0",
   f1 "plus" "float" [("fg", "float", "0.25"), ("bg", "float", "0.5")],
   f1 "plus" "color3" [("fg", "color3", "0.25,0.5,1"), ("bg", "color3", "0.5,0.5,0.5"), ("mix", "float", "0.5")],
   f1 "minus" "color3" [("fg", "color3", "0.25,0.5,1"), ("bg", "color3", "0.5,0.75,0.5")],
   f1 "minus" "float" [("fg", "float", "0.25"), ("bg", "float", "0.75"), ("mix", "float", "0.5")],
   f1 "difference" "color3" [("fg", "color3", "0.25,0.5,1"), ("bg", "color3", "0.5,0.25,0.5")],
   f1 "burn" "float" [("fg", "float", "0.5"), ("bg", "float", "0.75")],
   f1 "burn" "color3" [("fg", "color3", "0.5,0.25,1"), ("bg", "color3", "0.75,0.5,0.25"), ("mix", "float", "0.5")],
   f1 "burn" "float" [("fg", "float", "0"), ("bg", "float", "0.75")],
   f1 "dodge" "float" [("fg", "float", "0.5"), ("bg", "float", "0.25")],
   f1 "dodge" "color3" [("fg", "color3", "0.5,0.25,0.75"), ("bg", "color3", "0.25,0.5,0.125")],
   f1 "dodge" "float" [("fg", "float", "1"), ("bg", "float", "0.25")],
   f1 "screen" "float" [("fg", "float", "0.5"), ("bg", "float", "0.25")],
   f1 "screen" "color4" [("fg", "color4", "0.5,0.25,0.75,1"), ("bg", "color4", "0.25,0.5,0.125,0.5"), ("mix", "float", "0.5")],
   f1 "overlay" "float" [("fg", "float", "0.5"), ("bg", "float", "0.25")],
   f1 "overlay" "float" [("fg", "float", "0.5"), ("bg", "float", "0.75")],
   f1 "overlay" "float" [("fg", "float", "0.25"), ("bg", "float", "0.5")],
   f1 "overlay" "color3" [("fg", "color3", "0.5,0.25,0.75"), ("bg", "color3", "0.25,0.75,0.5"), ("mix", "float", "0.5")],
   f1 "over" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,1")],
   f1 "over" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,0.75"), ("mix", "float", "0.5")],
   f1 "in" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,0.75")],
   f1 "mask" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,0.75")],
   f1 "matte" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,0.75")],
   f1 "out" "color4" [("fg", "color4", "0.25,0.125,0.5,0.5"), ("bg", "color4", "0.5,0.5,0.25,0.75")],
   f1 "disjointover" "color4" [("fg", "color4", "0.25,0.125,0.5,0.25"), ("bg", "color4", "0.5,0.5,0.25,0.5")],
   f1 "disjointover" "color4" [("fg", "color4", "0.25,0.125,0.5,0.75"), ("bg", "color4", "0.5,0.25,0.25,0.5")],
   f1 "inside" "color3" [("in", "color3", "0.5,0.25,1"), ("mask", "float", "0.25")],
   f1 "inside" "float" [("in", "float", "0.5"), ("mask", "float", "0.25")],
   f1 "outside" "color3" [("in", "color3", "0.5,0.25,1"), ("mask", "float", "0.25")],
   f1 "ifgreater" "float" [("value1", "float", "0.5"), ("value2", "float", "0.25"), ("in1", "float", "1"), ("in2", "float", "2")],
   f1 "ifgreater" "float" [("value1", "float", "0.25"), ("value2", "float", "0.25"), ("in1", "float", "1"), ("in2", "float", "2")],
   f1 "ifgreater" "color3" [("value1", "float", "0"), ("value2", "float", "0.25"), ("in1", "color3", "1,1,1"), ("in2", "color3", "0.25,0.5,0.75")],
   f1 "ifgreater" "float" [("in1", "float", "1"), ("in2", "float", "2")],
   f1 "ifgreatereq" "float" [("value1", "float", "0.25"), ("value2", "float", "0.25"), ("in1", "float", "1"), ("in2", "float", "2")],
   f1 "ifgreatereq" "vector2" [("value1", "float", "0.125"), ("value2", "float", "0.25"), ("in1", "vector2", "1,1"), ("in2", "vector2", "2,3")],
   f1 "ifequal" "float" [("value1", "float", "0.25"), ("value2", "float", "0.25"), ("in1", "float", "1"), ("in2", "float", "2")],
   f1 "ifequal" "float" [("value1", "float", "0.25"), ("value2", "float", "0.5"), ("in1", "float", "1"), ("in2", "float", "2")],
   f1 "switch" "float" [("in1", "float", "10"), ("in2", "float", "20"), ("in3", "float", "30"), ("which", "float", "0")],
   f1 "switch" "float" [("in1", "float", "10"), ("in2", "float", "20"), ("in3", "float", "30"), ("which", "float", "1.75")],
   f1 "switch" "float" [("in1", "float", "10"), ("in2", "float", "20"), ("in3", "float", "30"), ("which", "float", "2")],
   f1 "switch" "float" [("in1", "float", "10"), ("in2", "float", "20"), ("in3", "float", "30"), ("which", "float", "-1")],
   f1 "switch" "float" [("in1", "float", "10"), ("in2", "float", "20"), ("in10", "float", "99"), ("which", "float", "25")],
   f1 "switch" "color3" [("in1", "color3", "1,0,0"), ("in2", "color3", "0,1,0"), ("which", "integer", "1")],
   f1 "extract" "float" [("in", "color3", "0.25,0.5,0.75"), ("index", "integer", "1")],
   f1 "extract" "float" [("in", "vector4", "0.25,0.5,0.75,2"), ("index", "integer", "3")],
   f1 "extract" "float" [("in", "vector2", "0.25,0.5")],
   f1 "convert" "color3" [("in", "float", "0.25")], f1 "convert" "vector4" [("in", "float", "0.25")],
   f1 "convert" "color4" [("in", "color3", "0.25,0.5,0.75")],
   f1 "convert" "color3" [("in", "color4", "0.25,0.5,0.75,0.5")],
   f1 "convert" "vector3" [("in", "color3", "0.25,0.5,0.75")],
   f1 "convert" "vector3" [("in", "vector2", "0.25,0.5")],
   f1 "convert" "vector2" [("in", "vector3", "0.25,0.5,0.75")],
   f1 "convert" "vector4" [("in", "vector3", "0.25,0.5,0.75")],
   f1 "convert" "color4" [("in", "vector4", "0.25,0.5,0.75,0.125")],
   f1 "convert" "vector3" [("in", "vector4", "0.25,0.5,0.75,0.125")],
   f1 "convert" "float" [("in", "integer", "3")],
   f1 "combine2" "vector2" [("in1", "float", "0.25"), ("in2", "float", "0.5")],
   f1 "combine2" "color4" [("in1", "color3", "0.25,0.5,0.75"), ("in2", "float", "0.5")],
   f1 "combine3" "color3" [("in1", "float", "0.25"), ("in2", "float", "0.5"), ("in3", "float", "0.75")],
   f1 "combine4" "vector4" [("in1", "float", "0.25"), ("in2", "float", "0.5"), ("in3", "float", "0.75"), ("in4", "float", "2")],
   { body := "<separate3 name=\"s\" type=\"multioutput\"><input name=\"in\" type=\"color3\" value=\"0.25,0.5,0.75\"/></separate3><dot name=\"n\" type=\"float\"><input name=\"in\" type=\"float\" nodename=\"s\" output=\"outg\"/></dot>" },
   { body := "<separate4 name=\"s\" type=\"multioutput\"><input name=\"in\" type=\"vector4\" value=\"0.25,0.5,0.75,2\"/></separate4><dot name=\"n\" type=\"float\"><input name=\"in\" type=\"float\" nodename=\"s\" output=\"outw\"/></dot>" },
   { body := "<separate2 name=\"s\" type=\"multioutput\"><input name=\"in\" type=\"vector2\" value=\"0.25,0.5\"/></separate2><dot name=\"n\" type=\"float\"><input name=\"in\" type=\"float\" nodename=\"s\" output=\"outx\"/></dot>" },
   f1 "rgbtohsv" "color3" [("in", "color3", "0.75,0.25,0.5")], f1 "rgbtohsv" "color3" [("in", "color3", "0.25,0.75,0.5")],
   f1 "rgbtohsv" "color3" [("in", "color3", "0.25,0.5,0.75")], f1 "rgbtohsv" "color3" [("in", "color3", "0.5,0.5,0.5")],
   f1 "rgbtohsv" "color3" [("in", "color3", "0,0,0")], f1 "rgbtohsv" "color3" [("in", "color3", "2,0.5,0.5")],
   f1 "rgbtohsv" "color4" [("in", "color4", "0.75,0.25,0.5,0.375")],
   f1 "hsvtorgb" "color3" [("in", "color3", "0,0.5,0.75")], f1 "hsvtorgb" "color3" [("in", "color3", "0.25,0.5,0.75")],
   f1 "hsvtorgb" "color3" [("in", "color3", "0.5,0.25,1")], f1 "hsvtorgb" "color3" [("in", "color3", "0.75,1,0.5")],
   f1 "hsvtorgb" "color3" [("in", "color3", "0.875,0.5,0.25")], f1 "hsvtorgb" "color3" [("in", "color3", "1.25,0.5,0.75")],
   f1 "hsvtorgb" "color3" [("in", "color3", "-0.25,0.5,0.75")], f1 "hsvtorgb" "color3" [("in", "color3", "0.375,0,0.75")],
   f1 "hsvtorgb" "color4" [("in", "color4", "0.625,0.5,0.75,0.375")],
   f1 "hsvadjust" "color3" [("in", "color3", "0.75,0.25,0.5"), ("amount", "vector3", "0.25,1,1")],
   f1 "hsvadjust" "color3" [("in", "color3", "0.75,0.25,0.5"), ("amount", "vector3", "0,4,1")],
   f1 "hsvadjust" "color3" [("in", "color3", "0.75,0.25,0.5"), ("amount", "vector3", "-0.5,0.5,2")],
   f1 "hsvadjust" "color3" [("in", "color3", "0.75,0.25,0.5")],
   f1 "hsvadjust" "color4" [("in", "color4", "0.25,0.75,0.5,0.625"), ("amount", "vector3", "0.125,0.5,0.5")],
   -- small graphs
   { body := "<add name=\"a\" type=\"float\"><input name=\"in1\" type=\"float\" value=\"0.25\"/><input name=\"in2\" type=\"float\" value=\"0.5\"/></add><multiply name=\"n\" type=\"float\"><input name=\"in1\" type=\"float\" nodename=\"a\"/><input name=\"in2\" type=\"float\" nodename=\"a\"/></multiply>" },
   { body := "<constant name=\"c\" type=\"color3\"><input name=\"value\" type=\"color3\" value=\"0.25,0.5,0.75\"/></constant><multiply name=\"m\" type=\"color3\"><input name=\"in1\" type=\"color3\" nodename=\"c\"/><input name=\"in2\" type=\"float\" value=\"2\"/></multiply><mix name=\"n\" type=\"color3\"><input name=\"fg\" type=\"color3\" nodename=\"m\"/><input name=\"bg\" type=\"color3\" nodename=\"c\"/><input name=\"mix\" type=\"float\" value=\"0.25\"/></mix>" },
   { body := "<combine3 name=\"c\" type=\"vector3\"><input name=\"in1\" type=\"float\" value=\"1\"/><input name=\"in2\" type=\"float\" value=\"2\"/><input name=\"in3\" type=\"float\" value=\"3\"/></combine3><extract name=\"e\" type=\"float\"><input name=\"in\" type=\"vector3\" nodename=\"c\"/><input name=\"index\" type=\"integer\" value=\"2\"/></extract><ifgreater name=\"n\" type=\"float\"><input name=\"value1\" type=\"float\" nodename=\"e\"/><input name=\"value2\" type=\"float\" value=\"2.5\"/><input name=\"in1\" type=\"float\" value=\"7\"/><input name=\"in2\" type=\"float\" value=\"9\"/></ifgreater>" }]

/-- Noise nodes at authored coordinates. Coordinates are dyadic so the lattice cell and the
fractional part are exact in binary32. -/
def noiseCases : List Case :=
  let pts2 := ["0.375,1.25", "-2.625,0.5", "7.0625,-3.8125", "0,0", "123.5,-45.25", "0.5,0.5"]
  let pts3 := ["0.375,1.25,-0.75", "-2.625,0.5,3.125", "7.0625,-3.8125,0.25", "1,2,3", "0.5,0.5,0.5"]
  (pts2.flatMap fun p =>
    [f1 "noise2d" "float" [("texcoord", "vector2", p)],
     f1 "noise2d" "float" [("amplitude", "float", "0.5"), ("pivot", "float", "0.25"), ("texcoord", "vector2", p)],
     f1 "noise2d" "color3" [("texcoord", "vector2", p)],
     f1 "noise2d" "vector3" [("amplitude", "vector3", "0.5,2,1"), ("pivot", "float", "0.125"), ("texcoord", "vector2", p)],
     f1 "cellnoise2d" "float" [("texcoord", "vector2", p)],
     f1 "cellnoise2d" "vector3" [("texcoord", "vector2", p)],
     f1 "fractal2d" "float" [("texcoord", "vector2", p)],
     f1 "fractal2d" "float" [("amplitude", "float", "2"), ("octaves", "integer", "5"), ("lacunarity", "float", "2.5"), ("diminish", "float", "0.25"), ("texcoord", "vector2", p)],
     f1 "fractal2d" "color3" [("octaves", "integer", "2"), ("texcoord", "vector2", p)]]) ++
  (pts3.flatMap fun p =>
    [f1 "noise3d" "float" [("position", "vector3", p)],
     f1 "noise3d" "float" [("amplitude", "float", "0.5"), ("pivot", "float", "0.25"), ("position", "vector3", p)],
     f1 "noise3d" "color3" [("position", "vector3", p)],
     f1 "noise3d" "vector3" [("amplitude", "vector3", "0.5,2,1"), ("pivot", "float", "0.125"), ("position", "vector3", p)],
     f1 "cellnoise3d" "float" [("position", "vector3", p)],
     f1 "cellnoise3d" "vector3" [("position", "vector3", p)],
     f1 "fractal3d" "float" [("position", "vector3", p)],
     f1 "fractal3d" "float" [("amplitude", "float", "2"), ("octaves", "integer", "4"), ("lacunarity", "float", "3"), ("diminish", "float", "0.75"), ("position", "vector3", p)],
     f1 "fractal3d" "color3" [("octaves", "integer", "2"), ("position", "vector3", p)]])

/-- Exact cases kept after the existing node and noise rows so their IDs stay stable. -/
def checkerboardCases : List Case :=
  [f1 "checkerboard" "color3" [("color1", "color3", "1,0.25,0.5"), ("color2", "color3", "0,0.5,1"), ("texcoord", "vector2", "0.0625,0.0625"), ("uvtiling", "vector2", "8,8"), ("uvoffset", "vector2", "0,0")],
   f1 "checkerboard" "color3" [("color1", "color3", "1,0.25,0.5"), ("color2", "color3", "0,0.5,1"), ("texcoord", "vector2", "0.1875,0.0625"), ("uvtiling", "vector2", "8,8"), ("uvoffset", "vector2", "0,0")],
   f1 "checkerboard" "color3" [("color1", "color3", "1,0.25,0.5"), ("color2", "color3", "0,0.5,1"), ("texcoord", "vector2", "0.125,0"), ("uvtiling", "vector2", "8,8"), ("uvoffset", "vector2", "0.25,0")],
   f1 "checkerboard" "color3" [("color1", "color3", "1,0.25,0.5"), ("color2", "color3", "0,0.5,1"), ("texcoord", "vector2", "-0.125,0"), ("uvtiling", "vector2", "8,8"), ("uvoffset", "vector2", "0,0")]]

/-- Samples derived from `NG_grid_color3`, including cases that distinguish floor-based modulo
from C `fmod` at negative UVs and that exercise the graph's staggered-row branch. -/
def gridCases : List Case :=
  [f1 "grid" "color3" [("texcoord", "vector2", "0.5,0.5"), ("thickness", "float", "0.1")],
   f1 "grid" "color3" [("texcoord", "vector2", "0,0.5"), ("thickness", "float", "0.1")],
   f1 "grid" "color3" [("texcoord", "vector2", "-0.25,0.5"), ("thickness", "float", "0.1")],
   f1 "grid" "color3" [("texcoord", "vector2", "0,1.25"), ("thickness", "float", "0.1"), ("staggered", "boolean", "true")],
   f1 "grid" "color3" [("texcoord", "vector2", "0,1.25"), ("thickness", "float", "0.1"), ("staggered", "boolean", "false")],
   f1 "grid" "color3" [("texcoord", "vector2", "0.25,0.5"), ("uvoffset", "vector2", "0.25,0"), ("thickness", "float", "0.1")],
   f1 "grid" "color3" [("texcoord", "vector2", "0.125,0.5"), ("thickness", "float", "0.25")]]

def crosshatchCases : List Case :=
  [f1 "crosshatch" "color3" [("texcoord", "vector2", "0.25,0.25"), ("thickness", "float", "0.1")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "0.125,0.5"), ("thickness", "float", "0.1")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "-0.25,0.75"), ("thickness", "float", "0.1")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "0.125,1.625"), ("thickness", "float", "0.1"), ("staggered", "boolean", "true")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "0.125,1.625"), ("thickness", "float", "0.1"), ("staggered", "boolean", "false")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "0.25,0"), ("uvoffset", "vector2", "0.125,0"), ("thickness", "float", "0.25")]]

def hexagonCases : List Case :=
  [f1 "hexagon" "float" [("texcoord", "vector2", "0,0")],
   f1 "hexagon" "float" [("texcoord", "vector2", "0.5,0")],
   f1 "hexagon" "float" [("texcoord", "vector2", "0.6,0.2")],
   f1 "hexagon" "float" [("texcoord", "vector2", "0.6,0.2"), ("center", "vector2", "0.1,0.2")]]

def booleanConditionalCases : List Case :=
  [f1 "ifgreater" "boolean" [("value1", "float", "0.5"), ("value2", "float", "0.25")],
   f1 "ifgreater" "boolean" [("value1", "integer", "1"), ("value2", "integer", "1")],
   f1 "ifgreatereq" "boolean" [("value1", "float", "0.25"), ("value2", "float", "0.25")],
   f1 "ifgreatereq" "boolean" [("value1", "integer", "-1"), ("value2", "integer", "0")],
   f1 "ifequal" "boolean" [("value1", "integer", "0"), ("value2", "integer", "0")],
   f1 "ifequal" "boolean" [("value1", "integer", "2"), ("value2", "integer", "0")],
   f1 "ifequal" "boolean" [("value1", "boolean", "true"), ("value2", "boolean", "false")]]

def lineCases : List Case :=
  [f1 "line" "float" [("texcoord", "vector2", "0.5,0.5")],
   f1 "line" "float" [("texcoord", "vector2", "0.5,0.25"), ("radius", "float", "0.25"),
     ("point1", "vector2", "0.25,0.5"), ("point2", "vector2", "0.75,0.5")],
   f1 "line" "float" [("texcoord", "vector2", "0.5,0.25"), ("radius", "float", "0.125"),
     ("point1", "vector2", "0.25,0.5"), ("point2", "vector2", "0.75,0.5")],
   f1 "line" "float" [("texcoord", "vector2", "0,0"), ("radius", "float", "-1"),
     ("point1", "vector2", "0,0"), ("point2", "vector2", "0,0")]]

def crosshatchNegativeCases : List Case :=
  [f1 "crosshatch" "color3" [("texcoord", "vector2", "0.25,0.25"), ("thickness", "float", "-0.1")],
   f1 "crosshatch" "color3" [("texcoord", "vector2", "0.125,1.625"), ("thickness", "float", "-0.1"),
     ("staggered", "boolean", "true")]]

def tiledCirclesCases : List Case :=
  [f1 "tiledcircles" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "0.5")],
   f1 "tiledcircles" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5")],
   f1 "tiledcircles" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcircles" "color3" [("texcoord", "vector2", "0.25,0.4"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcircles" "color3" [("texcoord", "vector2", "-0.1,-0.1"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcircles" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "-0.5")]]

def cloverleafCases : List Case :=
  [f1 "cloverleaf" "float" [("texcoord", "vector2", "0,0"), ("center", "vector2", "0,0"), ("radius", "float", "0.5")],
   f1 "cloverleaf" "float" [("texcoord", "vector2", "0.5,0.5"), ("center", "vector2", "0,0"), ("radius", "float", "0.5")],
   f1 "cloverleaf" "float" [("texcoord", "vector2", "0.25,0"), ("center", "vector2", "0,0"), ("radius", "float", "-0.5")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "0.5")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "0.25,0.4"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "-0.1,-0.1"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledcloverleafs" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "-0.5")]]

def tiledHexagonsCases : List Case :=
  [f1 "tiledhexagons" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "0.5")],
   f1 "tiledhexagons" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5")],
   f1 "tiledhexagons" "color3" [("texcoord", "vector2", "0,0"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledhexagons" "color3" [("texcoord", "vector2", "0.25,0.4"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledhexagons" "color3" [("texcoord", "vector2", "-0.1,-0.1"), ("size", "float", "0.5"), ("staggered", "boolean", "true")],
   f1 "tiledhexagons" "color3" [("texcoord", "vector2", "0.5,0.5"), ("size", "float", "-0.5")]]

def exactSqrtDistanceCases : List Case :=
  [un "sqrt" "float" "0.390625", un "sqrt" "float" "6.25",
   f1 "distance" "float" [("in1", "vector2", "0,0"), ("in2", "vector2", "3,4")],
   f1 "distance" "float" [("in1", "vector3", "0,0,0"), ("in2", "vector3", "1,2,2")]]

def constNode : Elem → Elem := id

/-- `constant` is the identity on its `value` input. It is not an operator node, so it is
handled here rather than in `stdNode`. -/
def semWithConstant (lib : List NodeDef) : Sem Val := fun op args out =>
  match lib.find? (·.name == op) with
  | some nd =>
    if nd.node == ("constant" : Str) then args.lookup "value".toList else stdSemPartial lib op args out
  | none => none

def evalCase (lib : List NodeDef) (c : Case) : Option Val :=
  match parseXml ("<materialx version=\"1.39\"><nodegraph name=\"t\">" ++ c.body ++ "</nodegraph></materialx>") with
  | .error _ => none
  | .ok root =>
    match root.children with
    | [g] =>
      let graph := buildGraph lib g.children [g, root]
      evalNode (semWithConstant lib) graph (fun _ => none) (graph.length + 1) c.node.toList c.out.toList
    | _ => none

/-- Categories `stdNode` defines; used to enumerate the standard library systematically. -/
def modelled : List String :=
  ["add", "subtract", "multiply", "divide", "modulo", "fract", "invert", "absval", "sign", "floor",
   "ceil", "round", "min", "max", "clamp", "mincomponent", "maxcomponent", "dot", "dotproduct",
   "crossproduct", "transpose", "determinant", "mix", "contrast", "remap", "smoothstep",
   "luminance", "saturate", "rgbtohsv", "hsvtorgb", "hsvadjust", "premult", "unpremult", "plus", "minus", "difference", "burn", "dodge",
   "screen", "overlay", "over", "in", "mask", "matte", "out", "disjointover", "inside", "outside",
   "ifgreater", "ifgreatereq", "ifequal", "switch", "extract", "convert", "combine2", "combine3",
   "combine4", "and", "or", "xor", "not"]

/-- A deterministic sample value for the `k`-th input of a node, by type. All channels are
dyadic rationals, non-zero and distinct, so float evaluation is exact for the linear nodes. -/
def sample (ty : String) (k : Nat) : Option String :=
  let fs : List String := ["0.75", "0.375", "0.625", "0.125", "0.875", "0.25", "0.5", "1.5", "2.25", "1.25"]
  let f (i : Nat) : String := fs.getD ((k * 3 + i) % fs.length) "0.5"
  let vec (n : Nat) : String := ",".intercalate ((List.range n).map f)
  match ty with
  | "float" => some (f 0)
  | "integer" => some (toString ((k % 3) + 1))
  | "boolean" => some (if k % 2 == 0 then "true" else "false")
  | "color3" | "vector3" => some (vec 3)
  | "color4" | "vector4" => some (vec 4)
  | "vector2" => some (vec 2)
  | "matrix33" => some (if k % 2 == 0 then "2,0,1, 1,3,2, 1,1,1" else "1,2,0, 0,1,4, 3,0,1")
  | "matrix44" => some (if k % 2 == 0 then "2,0,1,0, 1,3,2,0, 1,1,1,0, 4,5,6,1"
                        else "1,2,0,0, 0,1,4,0, 3,0,1,0, 0,0,0,1")
  | _ => none

/-- Two instances per standard-library definition of a modelled category: one that sets no
input (every default comes from the definition) and one that sets every input. The instance
names its definition, so the expected value does not depend on signature resolution. -/
def autoCases (lib : List NodeDef) : List Case :=
  (lib.filter fun nd => modelled.contains (String.ofList nd.node)).flatMap fun nd =>
    let cat := String.ofList nd.node
    let ty := String.ofList (nd.outType lib)
    let multi := ty == "multioutput"
    let ins := activeInputs lib lib.length nd
    let full := (List.range ins.length).filterMap fun k =>
      let p := ins.getD k ⟨[], [], none, none⟩
      (sample (String.ofList p.ty) k).map fun v =>
        s!"<input name=\"{String.ofList p.name}\" type=\"{String.ofList p.ty}\" value=\"{v}\"/>"
    if multi then [] else
    [{ body := s!"<{cat} name=\"n\" type=\"{ty}\" nodedef=\"{String.ofList nd.name}\"/>" },
     { body := s!"<{cat} name=\"n\" type=\"{ty}\" nodedef=\"{String.ofList nd.name}\">" ++
         String.join full ++ s!"</{cat}>" }]

/-- Clamp each ramp coordinate before interpolation, including outside the UV square. -/
def rampBoundaryCases : List Case :=
  [f1 "ramplr" "float" [("valuel", "float", "2"), ("valuer", "float", "6"), ("texcoord", "vector2", "-0.5,0.5")],
   f1 "ramplr" "float" [("valuel", "float", "2"), ("valuer", "float", "6"), ("texcoord", "vector2", "1.5,0.5")],
   f1 "ramptb" "float" [("valuet", "float", "8"), ("valueb", "float", "2"), ("texcoord", "vector2", "0.5,-0.5")],
   f1 "ramptb" "float" [("valuet", "float", "8"), ("valueb", "float", "2"), ("texcoord", "vector2", "0.5,1.5")],
   f1 "ramp4" "float" [("valuetl", "float", "10"), ("valuetr", "float", "20"), ("valuebl", "float", "0"), ("valuebr", "float", "8"), ("texcoord", "vector2", "-0.5,1.5")],
   f1 "ramp4" "float" [("valuetl", "float", "10"), ("valuetr", "float", "20"), ("valuebl", "float", "0"), ("valuebr", "float", "8"), ("texcoord", "vector2", "1.5,-0.5")],
   f1 "ramp4" "float" [("valuetl", "float", "10"), ("valuetr", "float", "20"), ("valuebl", "float", "0"), ("valuebr", "float", "8"), ("texcoord", "vector2", "1.5,0.25")],
   f1 "ramp4" "color3" [("valuetl", "color3", "1,2,3"), ("valuetr", "color3", "4,5,6"), ("valuebl", "color3", "7,8,9"), ("valuebr", "color3", "10,11,12"), ("texcoord", "vector2", "0.25,1.5")]]

/-- Exact negative, periodic and non-unit-normal cases. -/
def triangleReflectCases : List Case :=
  [f1 "trianglewave" "float" [("in", "float", "0")],
   f1 "trianglewave" "float" [("in", "float", "-1.25")],
   f1 "trianglewave" "float" [("in", "float", "-1.5")],
   f1 "trianglewave" "float" [("in", "float", "2.75")],
   f1 "trianglewave" "float" [("in", "float", "-2")],
   f1 "reflect" "vector3" [("in", "vector3", "1,2,3"), ("normal", "vector3", "0,0.5,0")],
   f1 "reflect" "vector3" [("in", "vector3", "1,2,3"), ("normal", "vector3", "1,1,0")]]

/-- Integer-power subset and graph-derived range/color correction. -/
def exactColorCorrectCases : List Case :=
  [f1 "power" "float" [("in1", "float", "2"), ("in2", "float", "-2")],
   f1 "safepower" "float" [("in1", "float", "-2"), ("in2", "float", "3")],
   f1 "range" "float" [("in", "float", "-0.25"), ("gamma", "float", "0.5")],
   f1 "range" "float" [("in", "float", "-0.25"), ("gamma", "float", "0.5"), ("doclamp", "boolean", "true")],
   f1 "colorcorrect" "color3" [("in", "color3", "0.25,0.5,0.75"), ("lift", "float", "0.25"), ("gain", "float", "0.5"), ("contrast", "float", "2"), ("exposure", "float", "1")],
   f1 "colorcorrect" "color4" [("in", "color4", "0.25,0.5,0.75,0.375")]]

/-- Rational powers whose nontrivial roots are exactly representable. -/
def exactFractionalPowerCases : List Case :=
  [f1 "power" "float" [("in1", "float", "32"), ("in2", "float", "0.2")],
   f1 "power" "float" [("in1", "float", "16"), ("in2", "float", "0.75")],
   f1 "power" "float" [("in1", "float", "16"), ("in2", "float", "-0.75")],
   f1 "safepower" "float" [("in1", "float", "-0.25"), ("in2", "float", "0.5")],
   f1 "range" "float" [("in", "float", "0.25"), ("gamma", "float", "2")],
   f1 "colorcorrect" "color3" [("in", "color3", "0.25,0.0625,1"), ("gamma", "float", "2")]]

def rows (lib : List NodeDef) : String := Id.run do
  let mut out := ""
  let mut id := 0
  for c in cases ++ autoCases lib ++ noiseCases ++ checkerboardCases ++ gridCases ++ crosshatchCases ++ hexagonCases ++ booleanConditionalCases ++ lineCases ++ crosshatchNegativeCases ++ tiledCirclesCases ++ cloverleafCases ++ tiledHexagonsCases ++ exactSqrtDistanceCases ++ rampBoundaryCases ++ triangleReflectCases ++ exactColorCorrectCases ++ exactFractionalPowerCases do
    let r := evalCase lib c
    let (kind, payload) := match r with
      | some v => ValueVec.canon v
      | none => ("none", "")
    out := out ++ row "MTLX_EVAL" [toString id, cstr c.body, cstr c.node, bit r.isSome,
      cstr kind, cstr payload]
    id := id + 1
  return out

/-- The standard library as a flat table an implementation without an XML library loader can
compile in: one `MTLX_STD_NODEDEF` row per definition followed by its active inputs. -/
def stdlibTable (lib : List NodeDef) : String := Id.run do
  let mut out := ""
  let mut first := 0
  for nd in lib do
    let ins := activeInputs lib lib.length nd
    out := out ++ row "MTLX_STD_NODEDEF" [cstrL nd.name, cstrL nd.node, cstrL (nd.outType lib),
      toString first, toString ins.length]
    first := first + ins.length
    for p in ins do
      out := out ++ row "MTLX_STD_INPUT" [cstrL p.name, cstrL p.ty, bit p.value.isSome,
        cstrL (match p.value with
               | some v => lexValue p.ty v
               | none => []), cstrL (p.defaultGeomProp.getD [])]
  return out

/-- MaterialX standard geometry-property definitions, preserving optional attributes. -/
def stdlibGeomprops (xml : String) : String :=
  match parseXml xml with
  | .error _ => ""
  | .ok root => (root.childrenOf "geompropdef").foldl (fun out e =>
      out ++ row "MTLX_STD_GEOMPROPDEF" [cstrL e.name, cstrL (e.attrD "type"),
        cstrL (e.attrD "geomprop"), bit (e.attr? "space").isSome,
        cstrL (e.attrD "space"), bit (e.attr? "index").isSome,
        cstrL (e.attrD "index")]) ""

def files (stdlibDefs : String) : List (String × String) :=
  let lib := match parseXml stdlibDefs with
    | .ok root => nodeDefsOf root
    | .error _ => []
  [("mtlx-eval.inc", header "Gen.Vectors.Ops" ++
      "// MTLX_EVAL(id, nodegraph_body, node, defined, kind, payload)\n" ++
      "//   The value of output `out` of `node`; payload channels are exact rationals num/den.\n" ++
      "//   Matrices are row-major. `defined` is 0 when the model gives the node no value.\n" ++
      rows lib),
   ("mtlx-stdlib-defs.inc", header "Gen.Vectors.Ops" ++
      "// The node definitions of libraries/stdlib/stdlib_defs.mtlx (MaterialX 1.39.6) with\n" ++
      "// inheritance applied.\n" ++
      "// MTLX_STD_NODEDEF(name, node, output_type, first_input, input_count)\n" ++
      "// MTLX_STD_INPUT(name, type, has_default, default, default_geomprop)   -- input_count rows per definition,\n" ++
      "//   numbered consecutively from 0 across the file (first_input indexes them)\n" ++
      stdlibTable lib),
   ("mtlx-stdlib-geomprops.inc", header "Gen.Vectors.Ops" ++
      "// MaterialX standard geometry property definitions.\n" ++
      "// MTLX_STD_GEOMPROPDEF(name, type, category, has_space, space, has_index, index)\n" ++
      stdlibGeomprops stdlibDefs)]

end Gen.OpsVec
