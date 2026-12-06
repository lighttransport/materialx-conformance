import Mathlib

/-!
EXT-SUPPORT: EXT-001 — finite midpoint refinement completion.

Adaptive midpoint pipelines refine a rectangle until a leaf classifier accepts it,
with an explicit depth fuel. This module proves the finite-pipeline obligations:
the search terminates by fuel, every refinement preserves the root area exactly,
and the number of emitted leaves is bounded by `2^fuel`. It is a self-contained
rational-arithmetic result; no measure, material derivative or external oracle is
assumed.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

structure UvRect where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
deriving Repr, DecidableEq

/-- Area of a closed UV rectangle (zero for a degenerate one). -/
def rectArea (r : UvRect) : Rat := (r.b - r.a) * (r.d - r.c)

def areaSum : List UvRect → Rat
  | [] => 0
  | r :: rs => rectArea r + areaSum rs

def umid (r : UvRect) : Rat := (r.a + r.b) / 2

/-- Fuel-bounded adaptive U-midpoint refinement. A rejected cell is split at its
    U midpoint; accepted cells and exhausted fuel emit the current cell. -/
def refineByU (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) : List UvRect :=
  match fuel with
  | 0 => [r]
  | n + 1 =>
      if ok r then [r] else
        let q := umid r
        refineByU n ok { r with b := q } ++ refineByU n ok { r with a := q }
termination_by fuel

/-- The refinement terminates at fuel zero by structural descent on the fuel. -/
theorem refineByU_terminates (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) :
    (refineByU fuel ok r).length ≤ 2 ^ fuel := by
  induction fuel generalizing r with
  | zero => simp [refineByU]
  | succ n ih =>
      unfold refineByU
      by_cases h : ok r
      · simp [h]
        exact Nat.one_le_two_pow
      · simp [h]
        have h1 := ih ({ r with b := umid r })
        have h2 := ih ({ r with a := umid r })
        rw [pow_succ]
        omega

theorem areaSum_append (l₁ l₂ : List UvRect) :
    areaSum (l₁ ++ l₂) = areaSum l₁ + areaSum l₂ := by
  induction l₁ with
  | nil => simp [areaSum]
  | cons r rs ih => simp [areaSum, ih, add_assoc]

/-- A refinement never changes the total area of the root rectangle. -/
theorem refineByU_area (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) :
    areaSum (refineByU fuel ok r) = rectArea r := by
  induction fuel generalizing r with
  | zero => simp [refineByU, areaSum]
  | succ n ih =>
      unfold refineByU
      by_cases h : ok r
      · simp [h, areaSum]
      · simp [h]
        rw [areaSum_append, ih, ih]
        simp [rectArea, umid]
        ring

def vmid (r : UvRect) : Rat := (r.c + r.d) / 2

/-- Fuel-bounded adaptive V-midpoint refinement, the axis twin of `refineByU`. -/
def refineByV (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) : List UvRect :=
  match fuel with
  | 0 => [r]
  | n + 1 =>
      if ok r then [r] else
        let q := vmid r
        refineByV n ok { r with d := q } ++ refineByV n ok { r with c := q }
termination_by fuel

theorem refineByV_terminates (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) :
    (refineByV fuel ok r).length ≤ 2 ^ fuel := by
  induction fuel generalizing r with
  | zero => simp [refineByV]
  | succ n ih =>
      unfold refineByV
      by_cases h : ok r
      · simp [h]
        exact Nat.one_le_two_pow
      · simp [h]
        have h1 := ih ({ r with d := vmid r })
        have h2 := ih ({ r with c := vmid r })
        rw [pow_succ]
        omega

theorem refineByV_area (fuel : Nat) (ok : UvRect → Bool) (r : UvRect) :
    areaSum (refineByV fuel ok r) = rectArea r := by
  induction fuel generalizing r with
  | zero => simp [refineByV, areaSum]
  | succ n ih =>
      unfold refineByV
      by_cases h : ok r
      · simp [h, areaSum]
      · simp [h]
        rw [areaSum_append, ih, ih]
        simp [rectArea, vmid]
        ring

theorem areaSum_eq_sum_map (l : List UvRect) : areaSum l = (l.map rectArea).sum := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [areaSum, ih, List.sum_cons]

theorem areaSum_flatMap (l : List UvRect) (f : UvRect → List UvRect) :
    areaSum (l.flatMap f) = (l.map (fun r => areaSum (f r))).sum := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_cons, areaSum_append, ih, List.sum_cons]

/-- Fuel-bounded refinement on both axes: first U, then V within each U leaf. -/
def refineUV (fuelU fuelV : Nat) (ok : UvRect → Bool) (r : UvRect) : List UvRect :=
  (refineByU fuelU ok r).flatMap (refineByV fuelV ok)

theorem refineUV_area (fuelU fuelV : Nat) (ok : UvRect → Bool) (r : UvRect) :
    areaSum (refineUV fuelU fuelV ok r) = rectArea r := by
  unfold refineUV
  rw [areaSum_flatMap]
  have hmap : (refineByU fuelU ok r).map (fun s => areaSum (refineByV fuelV ok s)) =
      (refineByU fuelU ok r).map rectArea := by
    apply List.map_congr_left
    intro s _
    exact refineByV_area fuelV ok s
  rw [hmap, ← areaSum_eq_sum_map, refineByU_area]

theorem length_flatMap_le (l : List UvRect) (f : UvRect → List UvRect) (n : Nat)
    (h : ∀ s ∈ l, (f s).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons r rs ih =>
      have hr := h r (by simp)
      have hrs := ih (fun s hs => h s (by simp [hs]))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      nlinarith

theorem refineUV_length (fuelU fuelV : Nat) (ok : UvRect → Bool) (r : UvRect) :
    (refineUV fuelU fuelV ok r).length ≤ 2 ^ (fuelU + fuelV) := by
  unfold refineUV
  have hlen := length_flatMap_le (refineByU fuelU ok r) (refineByV fuelV ok) (2 ^ fuelV)
    (fun s _ => refineByV_terminates fuelV ok s)
  have hU := refineByU_terminates fuelU ok r
  calc (List.flatMap (refineByV fuelV ok) (refineByU fuelU ok r)).length
      ≤ (refineByU fuelU ok r).length * 2 ^ fuelV := hlen
    _ ≤ 2 ^ fuelU * 2 ^ fuelV := Nat.mul_le_mul_right _ hU
    _ = 2 ^ (fuelU + fuelV) := by rw [pow_add]

theorem refineByU_zero (ok : UvRect → Bool) (r : UvRect) : refineByU 0 ok r = [r] := by simp [refineByU]
theorem refineByV_zero (ok : UvRect → Bool) (r : UvRect) : refineByV 0 ok r = [r] := by simp [refineByV]
theorem areaSum_nil : areaSum [] = 0 := rfl
theorem rectArea_zero_width (r : UvRect) : rectArea { r with b := r.a } = 0 := by
  unfold rectArea
  simp

theorem refineUV_zero (ok : UvRect → Bool) (r : UvRect) : refineUV 0 0 ok r = [r] := by
  simp [refineUV, refineByU, refineByV]

end MtlxSpec.Certified
