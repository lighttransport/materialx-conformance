import Mathlib
import MtlxSpec.Extension.VndfLaw
import MtlxSpec.Extension.CapMassEnergy

/-!
EXT-SUPPORT: EXT-001 — the visible-normal sampler, its law, and the energy theorem for it.

The sampler is the spherical-cap VNDF sampling (Dupuy–Benyoub): with the stretched view
`Vh = (sx, 0, sz) = (α·sv, 0, μ)/‖·‖` (`wo = (sv, 0, μ)`),

    φ = 2π·u1,   z = (1−u2)(1+sz) − sz,   rad = √(1−z²),
    Nh = (rad·cos φ + sx, rad·sin φ, z + sz),   h = (α·Nh.x, α·Nh.y, Nh.z),

and the incidence cosine is `(h·wo)/‖h‖`.  `vndf_numerator`/`vndf_norm_sq` show that
`h·wo` and `‖h‖²` are exactly the `Nf`, `Sf` of `CapMassGeom` at `(u2, ψ = |π − φ|)`
(`cos φ = −cos ψ`), so the box certificates are statements about this sampler, not about a
separately derived slice formula.  `vndfY_law` is the `hlaw` hypothesis.

Where `‖h‖ = 0` (the single point `u2 = 1, φ = π`, a null set) Lean's `x/0 = 0` makes the
cosine `0`; `vndf_bad_iff` states the equivalence for `‖h‖² > 0`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Set Binary32

/-- `(u1, u2)` uniform on the unit square. -/
noncomputable def unitSquare : Measure (ℝ × ℝ) :=
  volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitSquare := by
  refine ⟨?_⟩
  unfold unitSquare
  rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  simp

/-- Sampling coordinates `(u2, ψ)` of a sample `(u1, u2)`. -/
noncomputable def vndfY (p : ℝ × ℝ) : ℝ × ℝ := (p.2, psiOf p.1)

theorem vndfY_measurable : Measurable vndfY :=
  measurable_snd.prodMk (psiOf_measurable.comp measurable_fst)

/-- `hlaw`: the sampling coordinates are uniform on `[0,1] × [0,π]`. -/
theorem vndfY_law : unitSquare.map vndfY =
    ENNReal.ofReal (1 / Real.pi) • volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) := by
  have hY : vndfY = Prod.swap ∘ Prod.map psiOf id := by
    funext p; rfl
  have hm : unitSquare = (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    unfold unitSquare
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hY, ← Measure.map_map measurable_swap (psiOf_measurable.prodMap measurable_id), hm,
    ← Measure.map_prod_map _ _ psiOf_measurable measurable_id, psi_law, Measure.map_id,
    Measure.prod_smul_left, Measure.map_smul, Measure.prod_swap, Measure.prod_restrict,
    Measure.volume_eq_prod]
  exact measurable_swap.aemeasurable

/-- The unnormalised sampled half-vector `h`. -/
noncomputable def vndfHalf (α mu u1 u2 : ℝ) : ℝ × ℝ × ℝ :=
  (α * (radial (szOf α mu) u2 * Real.cos (2 * Real.pi * u1) + sxOf α mu),
   α * (radial (szOf α mu) u2 * Real.sin (2 * Real.pi * u1)),
   (1 - u2) * (1 + szOf α mu))

/-- Incidence cosine `(h·wo)/‖h‖` with `wo = (sv, 0, μ)`. -/
noncomputable def vndfCos (α mu u1 u2 : ℝ) : ℝ :=
  ((vndfHalf α mu u1 u2).1 * svOf mu + (vndfHalf α mu u1 u2).2.2 * mu) /
    √((vndfHalf α mu u1 u2).1 ^ 2 + (vndfHalf α mu u1 u2).2.1 ^ 2 + (vndfHalf α mu u1 u2).2.2 ^ 2)

theorem cos_two_pi_mul (u1 : ℝ) : Real.cos (2 * Real.pi * u1) = -Real.cos (psiOf u1) := by
  unfold psiOf
  rw [Real.cos_abs, Real.cos_pi_sub]
  ring_nf

theorem sin_sq_two_pi_mul (u1 : ℝ) : Real.sin (2 * Real.pi * u1) ^ 2 =
    1 - Real.cos (psiOf u1) ^ 2 := by
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * u1)
  rw [cos_two_pi_mul] at this
  linarith

theorem vndf_numerator (α mu u1 u2 : ℝ) :
    (vndfHalf α mu u1 u2).1 * svOf mu + (vndfHalf α mu u1 u2).2.2 * mu
      = Nf α mu (svOf mu) (sxOf α mu) (szOf α mu) u2 (psiOf u1) := by
  unfold vndfHalf Nf
  rw [cos_two_pi_mul]
  ring

theorem vndf_norm_sq (α mu u1 u2 : ℝ) :
    (vndfHalf α mu u1 u2).1 ^ 2 + (vndfHalf α mu u1 u2).2.1 ^ 2 + (vndfHalf α mu u1 u2).2.2 ^ 2
      = Sf α (sxOf α mu) (szOf α mu) u2 (psiOf u1) := by
  unfold vndfHalf Sf
  have hs := sin_sq_two_pi_mul u1
  rw [cos_two_pi_mul]
  have : (α * (radial (szOf α mu) u2 * Real.sin (2 * Real.pi * u1))) ^ 2
      = α ^ 2 * radial (szOf α mu) u2 ^ 2 * Real.sin (2 * Real.pi * u1) ^ 2 := by ring
  rw [this, hs]
  ring

/-- The sampler's incidence cosine is below `ρ` exactly when the certified bad predicate
holds (for `‖h‖² > 0`; the excluded point is a null set). -/
theorem vndf_bad_iff (α mu ρ u1 u2 : ℝ)
    (hS : 0 < Sf α (sxOf α mu) (szOf α mu) u2 (psiOf u1)) :
    vndfCos α mu u1 u2 < ρ ↔
      BadAt α mu ρ (svOf mu) (sxOf α mu) (szOf α mu) u2 (psiOf u1) := by
  unfold vndfCos BadAt
  rw [vndf_numerator, vndf_norm_sq]
  exact div_lt_iff₀ (Real.sqrt_pos.2 hS)

/-- Membership in the certified good set is "sampler incidence cosine `≥ ρ`" (away from the
null point `‖h‖ = 0`). -/
theorem mem_goodSetOf_iff_cos (α mu : ℚ) (p : ℝ × ℝ)
    (hS : 0 < Sf (α : ℝ) (sxOf α mu) (szOf α mu) (vndfY p).1 (vndfY p).2) :
    p ∈ goodSetOf α mu vndfY ↔ ((1 / 1000 : ℚ) : ℝ) ≤ vndfCos α mu p.1 p.2 := by
  unfold goodSetOf
  simp only [mem_setOf_eq]
  rw [← not_lt, not_iff_not]
  exact (vndf_bad_iff (α : ℝ) (mu : ℝ) ((1 / 1000 : ℚ) : ℝ) p.1 p.2 hS).symm

/-- The energy theorem for the concrete VNDF sampler on the unit square: no hypothesis on the
law of the sampling coordinates remains (`hY`, `hlaw` are proved). -/
theorem sampling_energy_vndf
    (α mu : ℚ) (hcell : (α, mu) ∈ gridCells)
    {f fh : ℝ × ℝ → ℝ} {v : ℝ}
    (a2 vb lb : ℝ × ℝ → Bits) {F Fh : ℝ × ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f unitSquare) (hfh : Integrable fh unitSquare)
    (hrange : ∀ x ∈ goodSetOf α mu vndfY, BitsRanged (a2 x) (vb x) (lb x))
    (hF : ∀ x ∈ goodSetOf α mu vndfY, Fl u24 (F x) (Fh x))
    (hW : ∀ x ∈ goodSetOf α mu vndfY, Fl u24 (Fh x * g2Rounded (a2 x) (vb x) (lb x)
      / g1Rounded (a2 x) (vb x)) (fh x))
    (hfeq : ∀ x ∈ goodSetOf α mu vndfY,
      f x = F x * g2Ideal (a2 x) (vb x) (lb x) / g1Ideal (a2 x) (vb x))
    (hE : ∫ x, f x ∂unitSquare ≤ 1 - 3 / 2000)
    (hv : Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂unitSquare) v) :
    v ≤ 1 :=
  sampling_energy_grid unitSquare α mu hcell vndfY_measurable vndfY_law a2 vb lb
    hf0 hf1 hfh0 hfh1 hf hfh hrange hF hW hfeq hE hv

end MtlxSpec.LobeError
