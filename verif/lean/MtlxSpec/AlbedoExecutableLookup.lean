import MtlxSpec.AlbedoInstalledEta
import MtlxSpec.AlbedoExecutableMax
import MtlxSpec.Binary32Finite
import MtlxSpec.Binary32To64

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: Native inclusive row/column loops, with zero-initialized maxima. -/
def rectangleMax (entry : Nat → Nat → Nat → Rat) (e j0 j1 i0 i1 : Nat) : Rat :=
  maxEntries ((List.range' j0 (j1+1-j0)).map fun j =>
    maxEntries ((List.range' i0 (i1+1-i0)).map fun i => entry e j i))

theorem maxEntries_map_le_one {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x, f x ≤ 1) : maxEntries (xs.map f) ≤ 1 := by
  apply maxEntries_le_one
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact h x

theorem rectangleMax_bounds (entry : Nat → Nat → Nat → Rat)
    (h : ∀ e j i, entry e j i ≤ 1) (e j0 j1 i0 i1 : Nat) :
    0 ≤ rectangleMax entry e j0 j1 i0 i1 ∧ rectangleMax entry e j0 j1 i0 i1 ≤ 1 := by
  refine ⟨maxEntries_nonneg _, ?_⟩
  apply maxEntries_map_le_one
  intro j
  exact maxEntries_map_le_one _ _ (h e j)

/-- Inclusive native loop ranges contain the oracle's covering cell. -/
theorem entry_le_rectangleMax (entry : Nat → Nat → Nat → Rat)
    (e j0 j1 i0 i1 j i : Nat) (hj : j0 ≤ j ∧ j ≤ j1) (hi : i0 ≤ i ∧ i ≤ i1) :
    entry e j i ≤ rectangleMax entry e j0 j1 i0 i1 := by
  have hjmem : j ∈ List.range' j0 (j1+1-j0) := by
    apply List.mem_range'.mpr
    refine ⟨j-j0, ?_, ?_⟩ <;> omega
  have himem : i ∈ List.range' i0 (i1+1-i0) := by
    apply List.mem_range'.mpr
    refine ⟨i-i0, ?_, ?_⟩ <;> omega
  have hinner := le_maxEntries
    ((List.range' i0 (i1+1-i0)).map fun k => entry e j k) (entry e j i)
    (List.mem_map.mpr ⟨i,himem,rfl⟩)
  have houter := le_maxEntries
    ((List.range' j0 (j1+1-j0)).map fun k =>
      maxEntries ((List.range' i0 (i1+1-i0)).map fun l => entry e k l))
    (maxEntries ((List.range' i0 (i1+1-i0)).map fun l => entry e j l))
    (List.mem_map.mpr ⟨j,hjmem,rfl⟩)
  exact hinner.trans houter

/-- A real-valued oracle bound transfers through the exact rational loop. -/
theorem oracle_le_rectangleMax (entry : Nat → Nat → Nat → Rat)
    (e j0 j1 i0 i1 j i : Nat) (hj : j0 ≤ j ∧ j ≤ j1) (hi : i0 ≤ i ∧ i ≤ i1)
    (E : ℝ) (hE : E ≤ (entry e j i : ℝ)) :
    E ≤ (rectangleMax entry e j0 j1 i0 i1 : ℝ) := by
  have hm := entry_le_rectangleMax entry e j0 j1 i0 i1 j i hj hi
  have hr : (entry e j i : ℝ) ≤ (rectangleMax entry e j0 j1 i0 i1 : ℝ) :=
    (Rat.cast_le (K := ℝ)).2 hm
  exact hE.trans hr

/-- Successful rectangle soundness at exact promoted inputs. Axis witnesses
are constructed from rounded operations, rather than supplied by the caller. -/
theorem binary64_rectangle_oracle (entry : Nat → Nat → Nat → Rat)
    (centres : Nat → ℝ) (hw : ℝ) (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (entry e j i : ℝ)) centres hw A)
    (mu al : Rat) (hm : 0 ≤ mu ∧ mu ≤ 1) (ha : 0 ≤ al ∧ al ≤ 1)
    (eta : ℝ) (e : Nat) (he : e < 4) (heta : |eta-centres e| ≤ hw)
    (i0 i1 j0 j1 : Nat)
    (hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
      ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ = some (i0,i1))
    (hj : checkedAxis 64 ⌊binary64AxisProduct al lookupEpsilon⌋
      ⌊binary64AxisProduct al (-lookupEpsilon)⌋ = some (j0,j1)) :
    A mu al eta ≤ (rectangleMax entry e j0 j1 i0 i1 : ℝ) := by
  obtain ⟨c,hc0,hc1,hci,hmu0,hmu1⟩ := binary64Axis_cell mu hm i0 i1 hi
  obtain ⟨d,hd0,hd1,hdj,hal0,hal1⟩ := binary64Axis_cell al ha j0 j1 hj
  apply oracle_le_rectangleMax entry e j0 j1 i0 i1 d c ⟨hd0,hd1⟩ ⟨hc0,hc1⟩
  exact hO e d c he (by omega) (by omega) mu al eta hmu0 hmu1 hal0 hal1 heta

/-- SPEC: LightRT cert_albedo_upper for finite promoted rational inputs.
Invalid parameter ranges, missing slabs and failed axes return the native 1.
NaN/Inf handling belongs to the bit-input wrapper, not this rational function. -/
def executableLookup (entry : Nat → Nat → Nat → Rat) (mu alpha eta : Rat) : Rat :=
  if ¬(0 < mu ∧ mu ≤ 1 ∧ 0 < alpha ∧ alpha ≤ 1) then 1
  else match selectEta eta installedEtaHalfwidth installedEtaSlabs with
  | none => 1
  | some slab =>
    match checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
        ⌊binary64AxisProduct mu (-lookupEpsilon)⌋,
      checkedAxis 64 ⌊binary64AxisProduct alpha lookupEpsilon⌋
        ⌊binary64AxisProduct alpha (-lookupEpsilon)⌋ with
    | some (i0,i1), some (j0,j1) => rectangleMax entry slab.1 j0 j1 i0 i1
    | _, _ => 1

/-- Successful finite input-to-oracle composition with installed slab selection.
Only the oracle and successful control-flow outcomes remain as premises. -/
theorem executableLookup_success_sound (entry : Nat → Nat → Nat → Rat)
    (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (entry e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta : Rat) (hm : 0 < mu ∧ mu ≤ 1) (ha : 0 < al ∧ al ≤ 1)
    (p : Nat × Rat)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p)
    (i0 i1 j0 j1 : Nat)
    (hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
      ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ = some (i0,i1))
    (hj : checkedAxis 64 ⌊binary64AxisProduct al lookupEpsilon⌋
      ⌊binary64AxisProduct al (-lookupEpsilon)⌋ = some (j0,j1)) :
    A mu al eta ≤ (executableLookup entry mu al eta : ℝ) := by
  have hc := installedEta_selection_cell_global eta p hs
  have hcr : |(eta : ℝ)-(installedEtaCentre p.1 : ℝ)| ≤ (installedEtaHalfwidth : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hc.2
    push_cast at h
    exact h
  have hg : 0 < mu ∧ mu ≤ 1 ∧ 0 < al ∧ al ≤ 1 := ⟨hm.1,hm.2,ha.1,ha.2⟩
  simp only [executableLookup,hg,not_true_eq_false,ite_false,hs,hi,hj]
  exact binary64_rectangle_oracle entry _ _ A hO mu al ⟨hm.1.le,hm.2⟩
    ⟨ha.1.le,ha.2⟩ eta p.1 hc.1 hcr i0 i1 j0 j1 hi hj

/-- A compensating lookup (<1) must come from the successful checked path.
This excludes every fallback without assuming its control-flow outcomes. -/
theorem executableLookup_compensating_sound (entry : Nat → Nat → Nat → Rat)
    (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (entry e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta : Rat)
    (hlt : executableLookup entry mu al eta < 1) :
    A mu al eta ≤ (executableLookup entry mu al eta : ℝ) := by
  by_cases hg : 0 < mu ∧ mu ≤ 1 ∧ 0 < al ∧ al ≤ 1
  · cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
    | none => simp [executableLookup,hg,hs] at hlt
    | some p =>
      cases hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
          ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ with
      | none => simp [executableLookup,hg,hs,hi] at hlt
      | some ip =>
        rcases ip with ⟨i0,i1⟩
        cases hj : checkedAxis 64 ⌊binary64AxisProduct al lookupEpsilon⌋
            ⌊binary64AxisProduct al (-lookupEpsilon)⌋ with
        | none => simp [executableLookup,hg,hs,hi,hj] at hlt
        | some jp =>
          rcases jp with ⟨j0,j1⟩
          exact executableLookup_success_sound entry A hO mu al eta
            ⟨hg.1,hg.2.1⟩ ⟨hg.2.2.1,hg.2.2.2⟩ p hs i0 i1 j0 j1 hi hj
  · simp [executableLookup,hg] at hlt

/-- Nonempty checked rectangles preserve a uniform entry lower bound. -/
theorem executableLookup_lower (entry : Nat → Nat → Nat → Rat) (b : Rat)
    (hb : b ≤ 1) (hl : ∀ e j i, b ≤ entry e j i) (mu al eta : Rat) :
    b ≤ executableLookup entry mu al eta := by
  by_cases hg : 0 < mu ∧ mu ≤ 1 ∧ 0 < al ∧ al ≤ 1
  · cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
    | none => simpa [executableLookup,hg,hs] using hb
    | some p =>
      cases hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
          ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ with
      | none => simpa [executableLookup,hg,hs,hi] using hb
      | some ip =>
        rcases ip with ⟨i0,i1⟩
        cases hj : checkedAxis 64 ⌊binary64AxisProduct al lookupEpsilon⌋
            ⌊binary64AxisProduct al (-lookupEpsilon)⌋ with
        | none => simpa [executableLookup,hg,hs,hi,hj] using hb
        | some jp =>
          rcases jp with ⟨j0,j1⟩
          have hi' := checkedAxis_bounds 64 _ _ i0 i1 hi
          have hj' := checkedAxis_bounds 64 _ _ j0 j1 hj
          have hentry := entry_le_rectangleMax entry p.1 j0 j1 i0 i1 j0 i0
            ⟨le_rfl,hj'.1⟩ ⟨le_rfl,hi'.1⟩
          simpa [executableLookup,hg,hs,hi,hj] using (hl p.1 j0 i0).trans hentry
  · simpa [executableLookup,hg] using hb

/-- All outcomes, including every fallback, stay in the installed table range. -/
theorem executableLookup_bounds (entry : Nat → Nat → Nat → Rat)
    (h : ∀ e j i, entry e j i ≤ 1) (mu alpha eta : Rat) :
    0 ≤ executableLookup entry mu alpha eta ∧ executableLookup entry mu alpha eta ≤ 1 := by
  unfold executableLookup
  split_ifs
  · split
    · norm_num
    · split
      · exact rectangleMax_bounds entry h _ _ _ _ _
      · norm_num
  · norm_num

/-- Full real-scale composition: compensating cells use the table oracle;
fallback scale one uses the independent single-scatter budget. -/
theorem executable_native_scaled_sound (entry : Nat → Nat → Nat → Rat)
    (h1 : ∀ e j i, entry e j i ≤ 1) (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (entry e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta : Rat)
    (R T reserve : ℝ) (hRT : R+T = A mu al eta)
    (hsingle : A mu al eta ≤ 1) (hr : 0 < reserve) :
    AlbedoTableCert.nativeScale (executableLookup entry mu al eta) reserve * R +
      AlbedoTableCert.nativeScale (executableLookup entry mu al eta) reserve * T ≤ 1 := by
  have hu0 : (0 : ℝ) ≤ (executableLookup entry mu al eta : ℝ) := by
    exact_mod_cast (executableLookup_bounds entry h1 mu al eta).1
  apply AlbedoTableCert.native_scaled_le_one
  · intro _; rwa [hRT]
  · intro hlt
    have hltq : executableLookup entry mu al eta < 1 := by exact_mod_cast hlt
    rw [hRT]
    exact executableLookup_compensating_sound entry A hO mu al eta hltq
  · linarith
  · exact hr.le

/-- SPEC: LightRT cert_albedo_upper binary32 input boundary. Exceptional
encodings fall back before rational computation, matching the native guard. -/
def bitLookup (entry : Nat → Nat → Nat → Rat) (mu al eta : UInt32) : Rat :=
  ((do
    let m ← Binary32.toRat mu
    let a ← Binary32.toRat al
    let e ← Binary32.toRat eta
    pure (executableLookup entry m a e)) : Option Rat).getD 1

theorem bitLookup_bounds (entry : Nat → Nat → Nat → Rat)
    (h : ∀ e j i, entry e j i ≤ 1) (mu al eta : UInt32) :
    0 ≤ bitLookup entry mu al eta ∧ bitLookup entry mu al eta ≤ 1 := by
  unfold bitLookup
  cases hm : Binary32.toRat mu <;> cases ha : Binary32.toRat al <;>
    cases he : Binary32.toRat eta <;> try simp_all only [Option.bind_none,
      Option.bind_some,Option.getD_none,Option.getD_some]
  all_goals try norm_num
  all_goals exact executableLookup_bounds entry h _ _ _

theorem bitLookup_exceptional_mu (entry : Nat → Nat → Nat → Rat)
    (mu al eta : UInt32) (h : Binary32.toRat mu = none) : bitLookup entry mu al eta = 1 := by
  simp [bitLookup,h]

/-- SPEC: Native input path explicitly promotes binary32 to binary64 before
lookup arithmetic. Exceptional finite-API rejection preserves fallback one. -/
def promotedBitLookup (entry : Nat → Nat → Nat → Rat) (mu al eta : UInt32) : Rat :=
  ((do
    let m ← (Binary64.promoteFinite mu).bind Binary64.toRat
    let a ← (Binary64.promoteFinite al).bind Binary64.toRat
    let e ← (Binary64.promoteFinite eta).bind Binary64.toRat
    pure (executableLookup entry m a e)) : Option Rat).getD 1

theorem promotedBitLookup_eq (entry : Nat → Nat → Nat → Rat) (mu al eta : UInt32) :
    promotedBitLookup entry mu al eta = bitLookup entry mu al eta := by
  simp only [promotedBitLookup,Binary64.promoteFinite_decode,bitLookup]

theorem promotedBitLookup_bounds (entry : Nat → Nat → Nat → Rat)
    (h : ∀ e j i, entry e j i ≤ 1) (mu al eta : UInt32) :
    0 ≤ promotedBitLookup entry mu al eta ∧ promotedBitLookup entry mu al eta ≤ 1 := by
  rw [promotedBitLookup_eq]
  exact bitLookup_bounds entry h mu al eta

end MtlxSpec.AlbedoTableLookup
