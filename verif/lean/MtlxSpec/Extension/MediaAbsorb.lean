import MtlxSpec.Extension.NestedMedia

/-!
# Each stretch inside glass is absorbed exactly once

A camera or lamp inside glass with a textured tint does not know the tint yet; LightRT
`examples/spectral_pt` then holds an estimate. A stretch of a path is absorbed in two places: the
flight step (`spt_med_leaving` and the line after it) and the surface step, which learns the
colour of the glass being left (`spt_k_shade_mode`, `spt_k_light_shade` and their GLSL copies).

Proved here: exactly one of the two applies, with the surface's colour when the stretch ends on
the inside of the glass the path is in, and that of the medium on top otherwise (`once`). The rule
at LightRT `3e4c7e4`, where the surface step absorbed whenever the glass it left had no colour
yet, absorbs a stretch twice where two glasses overlap (`old_twice`).

The stack and its top are those of `NestedMedia`. Not covered: the two steps of glass of a lobe
material (the flight step does not skip it), the estimate's accuracy, the graph that gives the
colour, emission by the surface the stretch ends on, and rounding.
-/

namespace MtlxSpec.Extension.MediaAbsorb

open NestedMedia

/-- A medium of the stack: whether its colour is known, and the colour or the estimate. -/
structure Med where
  mat : Nat
  known : Bool
  sigma : Rat
deriving DecidableEq, Repr

/-- The stack as `NestedMedia` sees it. -/
def mats (s : List Med) : Stack := s.map fun m => ⟨m.mat, 1⟩

def top (prio : Nat → Nat) (s : List Med) : Option Med :=
  (topIdx prio (mats s) none).bind (s[·]?)

/-- `spt_med_leaving`: the stretch ends on the inside of the top's glass, not yet known. -/
def leaving (prio : Nat → Nat) (s : List Med) (hit : Nat) (inside : Bool) : Bool :=
  inside && (top prio s).any fun m => !m.known && m.mat == hit

/-- The absorptions of one stretch: the flight step's, then the surface step's. `colour` is what
the surface gives. -/
def applied (prio : Nat → Nat) (s : List Med) (hit : Nat) (inside : Bool) (colour : Rat) :
    List Rat :=
  (if leaving prio s hit inside then [] else [((top prio s).map Med.sigma).getD 0]) ++
  (if (leftOf (mats s) hit inside).isSome && leaving prio s hit inside then [colour] else [])

/-- A stretch that leaves has a medium to leave: the surface step runs. -/
theorem leaving_left {prio : Nat → Nat} {s : List Med} {hit : Nat} {inside : Bool}
    (h : leaving prio s hit inside = true) : (leftOf (mats s) hit inside).isSome = true := by
  rw [leaving, Bool.and_eq_true] at h
  obtain ⟨hi, hm⟩ := h
  rw [Option.any_eq_true] at hm
  obtain ⟨m, hm, hp⟩ := hm
  obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 hm
  have hmem : m ∈ s := List.mem_of_getElem? hk
  have hmat : m.mat = hit := by simp_all
  have hc : count (mats s) hit ≠ 0 := by
    have : hit ∈ (mats s).map Entry.mat := by
      rw [mats, List.map_map]
      exact List.mem_map.2 ⟨m, hmem, hmat⟩
    exact (List.count_pos_iff.2 this).ne'
  rw [leftOf, ite_eq_left hi, Option.isSome_iff_ne_none]
  exact fun hn => hc ((latestOf_none _ _).1 hn)

theorem once (prio : Nat → Nat) (s : List Med) (hit : Nat) (inside : Bool) (colour : Rat) :
    applied prio s hit inside colour =
      [if leaving prio s hit inside then colour else ((top prio s).map Med.sigma).getD 0] := by
  unfold applied
  cases h : leaving prio s hit inside
  · simp
  · simp [leaving_left h]

/-- What the surface step keeps (`spt_med_learn`): the entry left, if it had no colour, now has
the surface's. -/
def learnt (s : List Med) (hit : Nat) (inside : Bool) (colour : Rat) : List Med :=
  match leftOf (mats s) hit inside with
  | some k => s.modify k fun m => if m.known then m else { m with known := true, sigma := colour }
  | none => s

/-- The surface step before: whenever the entry left had no colour. -/
def oldApplied (prio : Nat → Nat) (s : List Med) (hit : Nat) (inside : Bool) (colour : Rat) :
    List Rat :=
  (if leaving prio s hit inside then [] else [((top prio s).map Med.sigma).getD 0]) ++
  (if ((leftOf (mats s) hit inside).bind (s[·]?)).any (fun m => !m.known) then [colour] else [])

/-- Two textured glasses overlap and the path leaves the one that is not on top: two
absorptions for one stretch. -/
theorem old_twice :
    oldApplied id [⟨1, false, 2⟩, ⟨2, false, 3⟩] 1 true 5 = [3, 5] ∧
      applied id [⟨1, false, 2⟩, ⟨2, false, 3⟩] 1 true 5 = [3] := by
  decide

end MtlxSpec.Extension.MediaAbsorb
