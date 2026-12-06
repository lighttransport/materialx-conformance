import MtlxSpec.Bsdf
import Gen.Inc

/-!
Point-response vectors for LightRT's CPU isotropic dielectric GGX lobe. The
binary64 calculation mirrors the native operation order and compares against
the C float implementation with a tolerance. These vectors validate the
renderer implementation model; they do not assert full OpenPBR response parity.
-/
namespace Gen.BsdfFloatVec
open Gen

structure V3 where
  x : Float
  y : Float
  z : Float

def vadd (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def vdot (a b : V3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
def vnormalize (a : V3) : V3 :=
  let invLen := 1 / Float.sqrt (vdot a a)
  ⟨a.x * invLen, a.y * invLen, a.z * invLen⟩

def clampF (x lo hi : Float) : Float :=
  if x < lo then lo else if hi < x then hi else x

def smithG2 (alpha nDotV nDotL : Float) : Float := Id.run do
  if nDotV ≤ 0 || nDotL ≤ 0 then return 0
  let alpha2 := alpha * alpha
  let lv := Float.sqrt (alpha2 + (1 - alpha2) * nDotV * nDotV)
  let ll := Float.sqrt (alpha2 + (1 - alpha2) * nDotL * nDotL)
  return 2 * nDotV * nDotL / (nDotV * ll + nDotL * lv)

def response (roughness ior weight : Float) (color wo wi : V3) : V3 := Id.run do
  let h := vnormalize (vadd wo wi)
  let nDotH := h.z
  let nDotV := wo.z
  let nDotL := wi.z
  let vDotH := vdot wo h
  let rough := clampF roughness 0.02 1
  let alpha := rough * rough
  let alpha2 := alpha * alpha
  let d := nDotH * nDotH * (alpha2 - 1) + 1
  let distribution := alpha2 / (3.141592653589793 * d * d)
  let g := smithG2 alpha nDotV nDotL
  let dielectric := (ior - 1) / (ior + 1)
  let dielectric := dielectric * dielectric * weight
  let m := clampF (1 - vDotH) 0 1
  let m2 := m * m
  let m5 := m2 * m2 * m
  let scale := distribution * g / (4 * nDotV * nDotL)
  let channel (c : Float) :=
    let f0 := dielectric * c
    (f0 + (weight - f0) * m5) * scale
  return ⟨channel color.x, channel color.y, channel color.z⟩

structure Case where
  roughness : Float
  ior : Float
  weight : Float
  color : V3
  wo : V3
  wi : V3

def cases : List Case :=
  [ { roughness := 0.25, ior := 1.5, weight := 1.0,
      color := ⟨0.8, 0.4, 0.1⟩, wo := ⟨0, 0, 1⟩, wi := ⟨0.6, 0, 0.8⟩ },
    { roughness := 0.5, ior := 1.5, weight := 0.75,
      color := ⟨0.8, 0.4, 0.1⟩, wo := ⟨0.6, 0, 0.8⟩, wi := ⟨0, 0.8, 0.6⟩ },
    { roughness := 0.75, ior := 2.0, weight := 1.0,
      color := ⟨0.9, 0.7, 0.2⟩, wo := ⟨0.8, 0, 0.6⟩, wi := ⟨0.6, 0, 0.8⟩ },
    { roughness := 1.0, ior := 1.33, weight := 0.5,
      color := ⟨0.25, 0.6, 1.0⟩, wo := ⟨0.6, 0, 0.8⟩, wi := ⟨0.8, 0, 0.6⟩ },
    { roughness := 1.0, ior := 1.5, weight := 1.0,
      color := ⟨1, 0.5, 0.25⟩, wo := ⟨0.96, 0, 0.28⟩, wi := ⟨0, 0.96, 0.28⟩ } ]

/-- A binary64 value as an exact fraction over 2^40. -/
def fracStr (f : Float) : String :=
  let m := (Float.abs f * 1099511627776.0).round.toUInt64.toNat
  (if f < 0 && m != 0 then "-" else "") ++ toString m ++ "/1099511627776.0"

def channels (v : V3) : List Float := [v.x, v.y, v.z]

def rows : String := Id.run do
  let mut out := ""
  for (c, id) in cases.zipIdx do
    let expected := response c.roughness c.ior c.weight c.color c.wo c.wi
    let args := [toString id] ++
      ([c.roughness, c.ior, c.weight] ++ channels c.color ++
        channels c.wo ++ channels c.wi).map toString ++
      (channels expected).map fracStr
    out := out ++ row "MTLX_BSDF_RESPONSE" args
  return out

def files : List (String × String) :=
  [("bsdf-response.inc", header "Gen.Vectors.BsdfFloat" ++
      "// MTLX_BSDF_RESPONSE(id, roughness, ior, weight, color3, wo3, wi3, expected3)\n" ++
      "// LightRT CPU dielectric isotropic GGX response; expected values use 2^40 fractions.\n" ++
      rows)]

end Gen.BsdfFloatVec
