import MtlxSpec.VerifiedTrigError
import MtlxSpec.Binary32Encoding

namespace MtlxSpec.VerifiedTrig
open Real Binary32

noncomputable def realQuadrant (q : Nat) (s c : ℝ) : ℝ × ℝ :=
  match q%4 with
  | 0 => (s,c)
  | 1 => (c,-s)
  | 2 => (-s,-c)
  | _ => (-c,s)

theorem trig_quadrant (k : Nat) (r : ℝ) :
    (sin (r+(k:ℝ)*(π/2)),cos (r+(k:ℝ)*(π/2)))=realQuadrant k (sin r) (cos r) := by
  have hk : (k:ℝ)=(k%4:Nat)+4*(k/4:Nat) := by exact_mod_cast (Nat.mod_add_div k 4).symm
  have he : r+(k:ℝ)*(π/2)=(r+(k%4:Nat)*(π/2))+(k/4:Nat)*(2*π) := by rw [hk]; ring
  rw [he,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  have hq : k%4<4 := Nat.mod_lt _ (by norm_num)
  unfold realQuadrant
  interval_cases h : k%4 <;> simp [h,show (2:ℝ)*(π/2)=π by ring,
    show (3:ℝ)*(π/2)=π+π/2 by ring,sin_add,cos_add]

theorem reconstruct_value (q : Nat) (s c : UInt32) (hs : exponent s < 255) (hc : exponent c < 255) :
    ((value (reconstruct q s c).sinBits:ℝ),(value (reconstruct q s c).cosBits:ℝ))=
      realQuadrant q (value s:ℝ) (value c:ℝ) := by
  have hq : q%4<4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : q%4 <;> simp [reconstruct,realQuadrant,h,value_negate s hs,value_negate c hc]

theorem realQuadrant_error (q : Nat) (s c sr cr e : ℝ)
    (hs : |s-sr| ≤ e) (hc : |c-cr| ≤ e) :
    |(realQuadrant q s c).1-(realQuadrant q sr cr).1| ≤ e ∧
      |(realQuadrant q s c).2-(realQuadrant q sr cr).2| ≤ e := by
  have hsn : |-s+sr| ≤ e := by rw [show -s+sr=-(s-sr) by ring, abs_neg]; exact hs
  have hcn : |-c+cr| ≤ e := by rw [show -c+cr=-(c-cr) by ring, abs_neg]; exact hc
  have hq : q%4<4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : q%4 <;> simp [realQuadrant,h] <;> aesop

/-- Full magnitude path, including quadrant reconstruction. -/
theorem magnitude_path_error (a : Rat) (ha : 0 ≤ a) (hmax : (a:ℝ) ≤ (2:ℝ)^128) :
    let r := reduceMagnitude a
    let z := (Binary32.mul r.remainder r.remainder).bits
    let s := (Binary32.mul r.remainder (horner (roundedCoefficients sineCoefficients) z)).bits
    let c := horner (roundedCoefficients cosineCoefficients) z
    let out := reconstruct r.quadrant s c
    |(value out.sinBits:ℝ)-sin (a:ℝ)| ≤ (2:ℝ)^(-20:Int) ∧
      |(value out.cosBits:ℝ)-cos (a:ℝ)| ≤ (2:ℝ)^(-20:Int) := by
  let r := (reduceMagnitude a).remainder
  let z := (Binary32.mul r r).bits
  let s := (Binary32.mul r (horner (roundedCoefficients sineCoefficients) z)).bits
  let c := horner (roundedCoefficients cosineCoefficients) z
  obtain ⟨hrf,hra⟩ := reduceMagnitude_radius a
  obtain ⟨hzf,hza,_⟩ := square_properties r hrf hra
  have hsf := (sine_machine_error r hrf hra).1
  have hcf := (cosine_horner_properties z hzf hza).1
  have hserr := sine_shifted_error a ha hmax
  have hcerr := cosine_shifted_error a ha hmax
  have hqerr := realQuadrant_error (phaseInteger a).toNat (value s:ℝ) (value c:ℝ)
    (sin ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))) (cos ((a:ℝ)-(phaseInteger a:ℝ)*(π/2)))
    ((2:ℝ)^(-20:Int)) hserr hcerr
  have hk := phaseInteger_nonneg a ha
  have hcast : ((phaseInteger a).toNat:ℝ)=(phaseInteger a:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk
  have htrig := trig_quadrant (phaseInteger a).toNat ((a:ℝ)-(phaseInteger a:ℝ)*(π/2))
  rw [hcast,sub_add_cancel] at htrig
  rw [← htrig] at hqerr
  have hout := reconstruct_value (reduceMagnitude a).quadrant s c hsf hcf
  have hquad : realQuadrant (reduceMagnitude a).quadrant (value s:ℝ) (value c:ℝ)=
      realQuadrant (phaseInteger a).toNat (value s:ℝ) (value c:ℝ) := by
    rw [reduceMagnitude_quadrant]
    simp only [realQuadrant,Nat.mod_mod]
  rw [hquad] at hout
  change |(value (reconstruct (reduceMagnitude a).quadrant s c).sinBits:ℝ)-sin (a:ℝ)| ≤ _ ∧
    |(value (reconstruct (reduceMagnitude a).quadrant s c).cosBits:ℝ)-cos (a:ℝ)| ≤ _
  have hsin := congrArg Prod.fst hout
  have hcos := congrArg Prod.snd hout
  simp only [Prod.fst,Prod.snd] at hsin hcos
  rw [hsin,hcos]
  exact hqerr

theorem reconstruct_finite (q : Nat) (s c : UInt32) (hs : exponent s < 255) (hc : exponent c < 255) :
    exponent (reconstruct q s c).sinBits < 255 ∧ exponent (reconstruct q s c).cosBits < 255 := by
  have hq : q%4<4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : q%4 <;> simp [reconstruct,h,exponent_negate,hs,hc]

end MtlxSpec.VerifiedTrig
