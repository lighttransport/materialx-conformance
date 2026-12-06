import MtlxSpec.AlbedoTableCert

/-!
SPEC: LightRT `--energy-mode conservative` table lookup (doc/validation/certified-albedo.md).

Conditional real-arithmetic soundness for the index formulas of the native lookup `cert_albedo_upper` (LightRT `bsdf.c`) for any table
`entry e j i ∈ [0, 1]` of `NE × NA × NM` cells; `AlbedoTableConcrete` instantiates it with the
installed table.

* `axis_cover`: the native index range `⌊(m - ε) N⌋ .. min ⌊(m + ε) N⌋ (N - 1)` contains the
  cell `min ⌊x N⌋ (N - 1)` of the exact input `x`, when the binary32 input `m` is within `δ`
  of `x` and the binary64 products are within `ρ` of exact, provided `δ N + ρ < ε N`.
* `eta_cover`: the native eta test `|η_f - c| ≤ h - ε` (evaluated within `ρ`) puts the exact
  `η` in the certified slab `|η - c| ≤ h` when `δ + ρ ≤ ε`.
* `lookup_sound`, `conservative_sound`: under the certifier's claim (`OracleHolds`, the
  trusted oracle) the native maximum over the index ranges bounds the exact albedo, is
  `≤ 1`, and the shared scale gives `s R + s T ≤ 1`.
-/

/- The product/test error hypotheses are not derived from an IEEE binary64
execution model here. Floor/cast/clamp and early-return control flow must also
be connected separately before claiming native lookup correctness. -/

namespace MtlxSpec.AlbedoTableLookup

open MtlxSpec.AlbedoTableCert

/-- The certifier's claim: every entry bounds the exact albedo `A` on its closed cell. -/
def OracleHolds (NE NA NM : ℕ) (entry : ℕ → ℕ → ℕ → ℝ) (etaC : ℕ → ℝ) (hw : ℝ)
    (A : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ e j i : ℕ, e < NE → j < NA → i < NM → ∀ mu al eta : ℝ,
    (i : ℝ) / NM ≤ mu → mu ≤ ((i : ℝ) + 1) / NM →
    (j : ℝ) / NA ≤ al → al ≤ ((j : ℝ) + 1) / NA →
    |eta - etaC e| ≤ hw → A mu al eta ≤ entry e j i

/-- The native maximum over the index ranges `[j0, j1] × [i0, i1]`. -/
noncomputable def lookupMax (entry : ℕ → ℕ → ℕ → ℝ) (e j0 j1 i0 i1 : ℕ)
    (h : (Finset.Icc j0 j1 ×ˢ Finset.Icc i0 i1).Nonempty) : ℝ :=
  (Finset.Icc j0 j1 ×ˢ Finset.Icc i0 i1).sup' h (fun p => entry e p.1 p.2)

theorem lookupMax_le_one (entry : ℕ → ℕ → ℕ → ℝ) (h1 : ∀ e j i, entry e j i ≤ 1)
    (e j0 j1 i0 i1 : ℕ) (h) : lookupMax entry e j0 j1 i0 i1 h ≤ 1 :=
  Finset.sup'_le _ _ (fun p _ => h1 e p.1 p.2)

/-- One lookup axis. `x` exact in `[0, 1]`, `m` the binary32 input, `p0`/`p1` the binary64
values of `(m ∓ ε) N`. The cell `c = min ⌊x N⌋ (N - 1)` of `x` lies in the native range. -/
theorem axis_cover (N : ℕ) (hN : 0 < N) (x m ε δ ρ p0 p1 : ℝ)
    (hx1 : x ≤ 1) (hm : |m - x| ≤ δ) (hm1 : m ≤ 1)
    (hslack : δ * N + ρ < ε * N)
    (hp0 : |p0 - (m - ε) * N| ≤ ρ) (hp1 : |p1 - (m + ε) * N| ≤ ρ) :
    ⌊p0⌋ ≤ min ⌊x * N⌋ ((N : ℤ) - 1) ∧ min ⌊x * N⌋ ((N : ℤ) - 1) ≤ min ⌊p1⌋ ((N : ℤ) - 1) ∧
      ((min ⌊x * N⌋ ((N : ℤ) - 1) : ℤ) : ℝ) / N ≤ x ∧
      x ≤ (((min ⌊x * N⌋ ((N : ℤ) - 1) : ℤ) : ℝ) + 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_le] at hm hp0 hp1
  obtain ⟨hm_l, hm_r⟩ := hm
  obtain ⟨hp0_l, hp0_r⟩ := hp0
  obtain ⟨hp1_l, hp1_r⟩ := hp1
  have hδ : 0 ≤ δ := by linarith [abs_nonneg (m - x), neg_le_abs (m - x)]
  have e0 : p0 ≤ x * N := by nlinarith
  have e0' : p0 < N := by nlinarith
  have e1 : x * N ≤ p1 := by nlinarith
  refine ⟨le_min (Int.floor_mono e0) ?_, min_le_min_right _ (Int.floor_mono e1), ?_, ?_⟩
  · have : ⌊p0⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast e0')
    omega
  · rw [div_le_iff₀ hNr]
    have h1 : ((min ⌊x * N⌋ ((N : ℤ) - 1) : ℤ) : ℝ) ≤ (⌊x * N⌋ : ℝ) := by
      exact_mod_cast min_le_left _ _
    linarith [Int.floor_le (x * N)]
  · rw [le_div_iff₀ hNr]
    rcases le_total ⌊x * N⌋ ((N : ℤ) - 1) with h | h
    · rw [min_eq_left h]; linarith [Int.lt_floor_add_one (x * N)]
    · rw [min_eq_right h]; push_cast; nlinarith

/-- The eta test: native `|η_f - c| ≤ h - ε` within `ρ`, binary32 `η_f` within `δ` of `η`. -/
theorem eta_cover (eta etaF c h ε δ ρ : ℝ) (hf : |eta - etaF| ≤ δ)
    (htest : |etaF - c| ≤ h - ε + ρ) (hs : δ + ρ ≤ ε) : |eta - c| ≤ h := by
  have := abs_sub_le eta etaF c
  linarith

theorem lookup_sound (NE NA NM : ℕ) (entry : ℕ → ℕ → ℕ → ℝ) (h1 : ∀ e j i, entry e j i ≤ 1)
    (etaC : ℕ → ℝ) (hw : ℝ) (A : ℝ → ℝ → ℝ → ℝ) (hO : OracleHolds NE NA NM entry etaC hw A)
    (e : ℕ) (he : e < NE) (j0 j1 i0 i1 d c : ℕ) (hd : j0 ≤ d ∧ d ≤ j1) (hc : i0 ≤ c ∧ c ≤ i1)
    (hj1 : j1 < NA) (hi1 : i1 < NM) (mu al eta : ℝ)
    (hmu : (c : ℝ) / NM ≤ mu ∧ mu ≤ ((c : ℝ) + 1) / NM)
    (hal : (d : ℝ) / NA ≤ al ∧ al ≤ ((d : ℝ) + 1) / NA)
    (heta : |eta - etaC e| ≤ hw) :
    ∃ h, A mu al eta ≤ lookupMax entry e j0 j1 i0 i1 h ∧ lookupMax entry e j0 j1 i0 i1 h ≤ 1 := by
  have hmem : (d, c) ∈ Finset.Icc j0 j1 ×ˢ Finset.Icc i0 i1 :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hd, Finset.mem_Icc.mpr hc⟩
  refine ⟨⟨_, hmem⟩, ?_, lookupMax_le_one entry h1 _ _ _ _ _ _⟩
  have hA := hO e d c he (lt_of_le_of_lt hd.2 hj1) (lt_of_le_of_lt hc.2 hi1) mu al eta
    hmu.1 hmu.2 hal.1 hal.2 heta
  exact hA.trans (Finset.le_sup' (fun p => entry e p.1 p.2) hmem)

/-- Conditional composition with supplied valid indices and cell membership: with `R + T` the exact interface albedo, the native shared scale
`s = 1 / min 1 (up + δ)` over the looked-up `up` never creates energy. -/
theorem conservative_sound (NE NA NM : ℕ) (entry : ℕ → ℕ → ℕ → ℝ)
    (h0 : ∀ e j i, 0 ≤ entry e j i) (h1 : ∀ e j i, entry e j i ≤ 1)
    (etaC : ℕ → ℝ) (hw : ℝ) (A : ℝ → ℝ → ℝ → ℝ) (hO : OracleHolds NE NA NM entry etaC hw A)
    (e : ℕ) (he : e < NE) (j0 j1 i0 i1 d c : ℕ) (hd : j0 ≤ d ∧ d ≤ j1) (hc : i0 ≤ c ∧ c ≤ i1)
    (hj1 : j1 < NA) (hi1 : i1 < NM) (mu al eta R T δ : ℝ)
    (hmu : (c : ℝ) / NM ≤ mu ∧ mu ≤ ((c : ℝ) + 1) / NM)
    (hal : (d : ℝ) / NA ≤ al ∧ al ≤ ((d : ℝ) + 1) / NA)
    (heta : |eta - etaC e| ≤ hw) (hRT : R + T = A mu al eta) (hδ : 0 < δ) :
    ∃ h, scale (lookupMax entry e j0 j1 i0 i1 h) δ * R +
      scale (lookupMax entry e j0 j1 i0 i1 h) δ * T ≤ 1 := by
  obtain ⟨h, hA, hle⟩ := lookup_sound NE NA NM entry h1 etaC hw A hO e he j0 j1 i0 i1 d c hd hc
    hj1 hi1 mu al eta hmu hal heta
  refine ⟨h, scaled_le_one R T _ δ (hRT ▸ hA) hle hδ.le ?_⟩
  have hmem : (d, c) ∈ Finset.Icc j0 j1 ×ˢ Finset.Icc i0 i1 :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hd, Finset.mem_Icc.mpr hc⟩
  have : 0 ≤ lookupMax entry e j0 j1 i0 i1 h :=
    (h0 e d c).trans (Finset.le_sup' (fun p => entry e p.1 p.2) hmem)
  linarith

/-- Exact slack inequality for the proposed native error budgets. This does not
prove that IEEE binary64 operations satisfy those budgets. -/
theorem native_slack : (2 : ℝ)⁻¹ ^ 24 * 64 + (2 : ℝ)⁻¹ ^ 45 < 1e-5 * 64 := by norm_num

end MtlxSpec.AlbedoTableLookup
