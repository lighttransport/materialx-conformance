import MtlxSpec.Extension.LightBsdfCameraInputs

/-! EXT-SUPPORT: EXT-004 — continuous transmission from prepared directional terms. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Lower hemisphere,
with dot products taken after orienting the transmission half vector.
When the walk samples thick glass there is no continuous glass lobe. -/
structure Transmission where
  metalness : Input
  transmission : Input
  color : Input
  coatThrough : Input
  whiteThrough : Input
  back : Input
  eta : Input
  voh : Input
  vih : Input
  visible : Input
  mask : Input
  power : Input
  lambert : Input
  probGlass : Input
  probDown : Input
  thin : Bool
  walk : Bool
  tint : Bool

structure TransmissionTerms where
  scale : ℚ
  single : ℚ
  compensation : ℚ
  pdf : ℚ

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Recompute the direction
Jacobian in each arithmetic model. Reject singular divisions. -/
def Transmission.terms (s : Transmission) (device : Bool) : Option TransmissionTerms := do
  let read := fun a : Input => if device then a.device else a.ref
  let r := fun x : ℚ => if device then round32 x else x
  let mul := fun x y => r (x*y)
  let clamp := fun a => max 0 (min 1 (read a))
  let m := clamp s.metalness
  let tw := clamp s.transmission
  let tint := if s.thin || s.tint then clamp s.color else 1
  let scale := mul (mul (mul (read s.coatThrough) (r (1-m))) tw) tint
  let lam := read s.lambert
  let comp := if s.thin then mul (mul (read s.whiteThrough) (r (1-read s.back))) lam else 0
  let down := if s.thin then mul (read s.probDown) lam else 0
  let h := read s.voh
  let k := read s.vih
  if h ≤ 0 ∨ (s.thin = false ∧ (s.walk = true ∨ 0 ≤ k)) then
    return ⟨scale,0,comp,down⟩
  let d ← if s.thin then do
      let den := mul 4 h
      guard (0 < den)
      pure (r (read s.visible / den))
    else do
      guard (0 < read s.eta)
      let e := r (1/read s.eta)
      let z := r (h + mul e k)
      let den := mul z z
      guard (0 < den)
      let jac := r (mul (mul e e) (-k) / den)
      pure (mul (read s.visible) jac)
  let pass := r (1-read s.power)
  let val := mul (mul pass (read s.mask)) d
  let pdf := r (mul (mul (read s.probGlass) pass) d + down)
  return ⟨scale,val,comp,pdf⟩

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Embed scale times
(single plus compensation) in the common optical weight calculation. -/
def Transmission.prepare (s : Transmission) : Option Optical := do
  let a ← s.terms false
  let b ← s.terms true
  let o : Optical := ⟨⟨0,0⟩,⟨a.scale,b.scale⟩,⟨a.single,b.single⟩,
    ⟨a.compensation,b.compensation⟩,⟨0,0⟩,⟨a.pdf,b.pdf⟩,false,false⟩
  if 0 ≤ o.value ∧ 0 ≤ o.pdf.ref ∧ (o.pdf.ref = 0 → o.value = 0) then some o else none

theorem Transmission.valid {s : Transmission} {o : Optical} (h : s.prepare = some o) :
    o.valid := by
  unfold prepare at h
  cases ha : s.terms false <;> cases hb : s.terms true <;> simp [ha,hb] at h
  obtain ⟨ok,rfl⟩ := h
  exact ok

theorem Transmission.weight_ok {s : Transmission} {o : Optical} (h : s.prepare = some o) :
    o.bound.covers o.weight ∧ 0 ≤ (o.weight:ℝ) :=
  o.ok (Transmission.valid h)

end MtlxSpec.Extension.LightBsdfFilm.F32
