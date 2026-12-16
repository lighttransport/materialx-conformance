import MtlxSpec.Extension.LightBsdfCompensation

/-! EXT-SUPPORT: EXT-003 — compensation for rounded table coordinates.

SUPERSEDED as the renderer's method (see `LightBsdfCompensation`): the renderer compensates thick
glass with a random walk, not a table lookup. Kept because `LightBsdfPrepare` builds on it. -/
namespace MtlxSpec.LightBsdf
open Real Transport Certified AlbedoTableLookup

/-- SPEC: MaterialX.PBRSpec.md L284-350
A decoded coordinate with an absolute bound on its preparation error. -/
structure LookupAxis where
  value : ℚ
  radius : ℚ
  nonneg : 0 ≤ radius

namespace LookupAxis

def lo (x : LookupAxis) := x.value - x.radius
def hi (x : LookupAxis) := x.value + x.radius

def Covers (x : LookupAxis) (v : ℝ) : Prop := (x.lo : ℝ) ≤ v ∧ v ≤ (x.hi : ℝ)

theorem covers_value (x : LookupAxis) : x.Covers x.value := by
  unfold Covers lo hi
  push_cast
  have hr : (0 : ℝ) ≤ x.radius := by exact_mod_cast x.nonneg
  constructor <;> linarith

/-- SPEC: MaterialX.PBRSpec.md L284-350
Include both cells at an exact interior grid boundary. -/
def cells (x : LookupAxis) : List ℕ :=
  (List.range 64).filter fun i =>
    decide ((i:ℚ) / 64 ≤ x.hi ∧ x.lo ≤ ((i:ℚ)+1) / 64)

theorem mem_cells (x : LookupAxis) (v : ℝ) (hv : x.Covers v) (i : ℕ) (hi : i < 64)
    (hl : (i:ℝ)/64 ≤ v) (hu : v ≤ ((i:ℝ)+1)/64) : i ∈ x.cells := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hi, decide_eq_true ?_⟩
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hl.trans hv.2
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hv.1.trans hu

theorem covered_cell (x : LookupAxis) (v : ℝ) (hv : x.Covers v)
    (h0 : 0 < v) (h1 : x.hi ≤ 1) :
    ∃ i ∈ x.cells, i < 64 ∧ (i:ℝ)/64 ≤ v ∧ v ≤ ((i:ℝ)+1)/64 := by
  have hv1 := hv.2.trans (show (x.hi:ℝ) ≤ 1 by exact_mod_cast h1)
  obtain ⟨i, _, hi, hl, hu⟩ := grid_cell 64 (by decide) v 0 (by simpa using h0.le)
    hv1 (by decide)
  norm_num at hl hu
  exact ⟨i, x.mem_cells v hv i hi hl hu, hi, hl, hu⟩

end LookupAxis

/-- SPEC: MaterialX.PBRSpec.md L284-350
The proposed slab is checked against the entire IOR interval. -/
structure LookupBox where
  mu : LookupAxis
  alpha : LookupAxis
  eta : LookupAxis
  slab : ℕ

namespace LookupBox

def Covers (b : LookupBox) (m a e : ℝ) : Prop :=
  b.mu.Covers m ∧ b.alpha.Covers a ∧ b.eta.Covers e

def supported (b : LookupBox) : Bool :=
  decide (0 < b.mu.lo ∧ b.mu.hi ≤ 1 ∧ 0 < b.alpha.lo ∧ b.alpha.hi ≤ 1 ∧
    b.slab < 4 ∧ installedEtaCentre b.slab - installedEtaHalfwidth ≤ b.eta.lo ∧
    b.eta.hi ≤ installedEtaCentre b.slab + installedEtaHalfwidth ∧
    (b.eta.hi < 1 ∨ 1 < b.eta.lo))

/-- SPEC: MaterialX.PBRSpec.md L284-350
An entry of one disables compensation for the entire box. -/
def upper (b : LookupBox) : ℚ :=
  if b.supported then
    max (1/2) (maxEntries (b.alpha.cells.map fun j =>
      maxEntries (b.mu.cells.map fun i => installedEntryQ b.slab j i)))
  else 1

def gain (b : LookupBox) : ℚ := binary64NativeScale b.upper

theorem fallback (b : LookupBox) (h : b.supported = false) : b.gain = 1 := by
  simp [gain, upper, h, binary64NativeScale]

theorem index_matched (b : LookupBox) (h : b.eta.Covers 1) : b.gain = 1 := by
  apply fallback
  have hl : b.eta.lo ≤ 1 := by exact_mod_cast h.1
  have hu : 1 ≤ b.eta.hi := by exact_mod_cast h.2
  simp [supported, not_lt.mpr hl, not_lt.mpr hu]

theorem entry_le (b : LookupBox) (hs : b.supported = true) (j i : ℕ)
    (hj : j ∈ b.alpha.cells) (hi : i ∈ b.mu.cells) :
    installedEntryQ b.slab j i ≤ b.upper := by
  rw [upper, if_pos hs]
  apply le_max_of_le_right
  let row := fun k => maxEntries (b.mu.cells.map fun l => installedEntryQ b.slab k l)
  have h : installedEntryQ b.slab j i ≤ row j :=
    le_maxEntries _ _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact h.trans (le_maxEntries _ _ (List.mem_map.mpr ⟨j, hj, rfl⟩))

theorem uncertified (b : LookupBox) (j i : ℕ) (hj : j ∈ b.alpha.cells)
    (hi : i ∈ b.mu.cells) (hu : installedEntryQ b.slab j i = 1) : b.gain = 1 := by
  cases hs : b.supported with
  | false => exact b.fallback hs
  | true => exact binary64_scale_fallback _ (hu ▸ b.entry_le hs j i hj hi)

theorem gain_safe (b : LookupBox) (cert : UsefulInstalledAlbedoCertificates)
    (m a e : ℝ) (h : b.Covers m a e) (hm : 0 < m) (ha : 0 < a) (he : 0 ≤ e) :
    0 ≤ (b.gain : ℝ) ∧ (b.gain : ℝ) * visibleNormalAlbedo m a e ≤ 1 := by
  have low : 1/2 ≤ b.upper := by
    unfold upper
    split
    · exact le_max_left _ _
    · norm_num
  unfold gain
  refine ⟨by exact_mod_cast binary64_scale_nonneg _ low,
    binary64_scale_real_energy _ _ low (visibleNormalAlbedo_unit m a e hm ha he).2 ?_⟩
  intro hu
  have hs : b.supported = true := by
    by_contra hn
    simp [upper, hn] at hu
  have hd := of_decide_eq_true (show decide _ = true from hs)
  obtain ⟨_, hm1, _, ha1, hslab, hl, hh, _⟩ := hd
  obtain ⟨i, hi, hi64, hml, hmh⟩ := b.mu.covered_cell m h.1 hm hm1
  obtain ⟨j, hj, hj64, hal, hah⟩ := b.alpha.covered_cell a h.2.1 ha ha1
  have hentry := b.entry_le hs j i hj hi
  have hcell := cert b.slab j i hslab hj64 hi64 (hentry.trans_lt hu)
  apply le_trans (hcell m a e hml hmh hal hah ?_) (by exact_mod_cast hentry)
  have hlow : (installedEtaCentre b.slab : ℝ) - installedEtaHalfwidth ≤ b.eta.lo := by
    exact_mod_cast hl
  have hhigh : (b.eta.hi : ℝ) ≤ installedEtaCentre b.slab + (installedEtaHalfwidth : ℝ) := by
    exact_mod_cast hh
  rw [abs_le]
  constructor <;> linarith [h.2.2.1, h.2.2.2]

/-- At one absorption depth the gain multiplies reflection and tinted transmission.
The white and black limits recover the clear and reflection-only energies. -/
theorem energy_at_depth (b : LookupBox) (cert : UsefulInstalledAlbedoCertificates)
    (θ a e d c : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (ha : 0 < a) (he : 0 ≤ e)
    (hd : 0 < d) (h : b.Covers (cos θ) a e) :
    let safe := b.gain_safe cert _ _ _ h (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩) ha he
    let r := thinAlbedo (splitWall (cos θ) a e 0 he) (cos θ) a
    (compensatedGlass θ a e ha he ht ht1 c d d b.gain safe.1 safe.2).energy =
      b.gain * (r + clamp01 c * (visibleNormalAlbedo (cos θ) a e - r)) := by
  dsimp only
  rw [compensated_energy, tintedGlass_energy _ _ _ ha, thickTint_at_depth c d hd]

end LookupBox

/-- SPEC: MaterialX.PBRSpec.md L284-350
Apply the shared clear-interface gain after transmission-only Beer tint. -/
noncomputable def enclosedSurface (U : SplitSumUpper) (cert : UsefulInstalledAlbedoCertificates)
    (p : Params) (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (b : LookupBox) (h : b.Covers (cos θ) (alphaOf p.specular_roughness)
      (etaOf p.specular_ior inside)) (i : Fin 3) : EnergyLobe sampleMeasure := by
  have hm : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩
  have safe := b.gain_safe cert _ _ _ h hm (alphaOf_pos _) (etaOf_nonneg _ _)
  exact surfaceWithGlass U (wall p θ i) p
    (compensatedGlass θ _ _ (alphaOf_pos p.specular_roughness)
      (etaOf_nonneg p.specular_ior inside) ht ht1 (p.transmission_color i) d s
      b.gain safe.1 safe.2) θ ht ht1 i

theorem enclosedSurface_energy (U : SplitSumUpper) (cert : UsefulInstalledAlbedoCertificates)
    (p : Params) (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (b : LookupBox) (h : b.Covers (cos θ) (alphaOf p.specular_roughness)
      (etaOf p.specular_ior inside)) :
    IntegratedBsdfBudget sampleMeasure
      (energyLobesBsdf (enclosedSurface U cert p inside d s θ ht ht1 b h)) :=
  energyLobesBsdf_budget _

end MtlxSpec.LightBsdf
