import MtlxSpec.AlbedoCachedWitness
import MtlxSpec.AlbedoRegionOracle

namespace MtlxSpec.Certified

/-- SPEC: MaterialX.PBRSpec.md L319-350
Restrict one material parameter to either side of a closed split. -/
def restrictAlbedoParameter (params : RationalAlbedoParameters) (axis : Fin 3)
    (cut : Rat) (lowerHalf : Bool) : RationalAlbedoParameters :=
  Function.update params axis (if lowerHalf then ⟨(params axis).lower, cut⟩
    else ⟨cut, (params axis).upper⟩)

/-- SPEC: MaterialX.PBRSpec.md L319-350
Pointwise energy bound across all material parameters in a closed box. -/
def UniformVisibleAlbedoBound (params : RationalAlbedoParameters) (upper : Rat) : Prop :=
  ∀ point : Fin 3 → ℝ, (∀ axis, (params axis).Contains (point axis)) →
    0 < point 0 → 0 < point 1 → 0 ≤ point 2 →
    visibleNormalAlbedo (point 0) (point 1) (point 2) ≤ (upper : ℝ)

theorem uniformVisibleAlbedoBound_split (params : RationalAlbedoParameters) (axis : Fin 3)
    (cut upper : Rat)
    (left : UniformVisibleAlbedoBound (restrictAlbedoParameter params axis cut true) upper)
    (right : UniformVisibleAlbedoBound (restrictAlbedoParameter params axis cut false) upper) :
    UniformVisibleAlbedoBound params upper := by
  intro point hp hmu halpha heta
  rcases le_total (point axis) (cut : ℝ) with hcut | hcut
  · apply left point _ hmu halpha heta
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [restrictAlbedoParameter, IntegralBounds.Contains] using ⟨(hp axis).1, hcut⟩
    · simpa [restrictAlbedoParameter, Function.update_of_ne hi] using hp i
  · apply right point _ hmu halpha heta
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [restrictAlbedoParameter, IntegralBounds.Contains] using ⟨hcut, (hp axis).2⟩
    · simpa [restrictAlbedoParameter, Function.update_of_ne hi] using hp i

/-- SPEC: MaterialX.PBRSpec.md L319-350
Adaptive subdivision: each half may carry a different certified upper bound. -/
theorem uniformVisibleAlbedoBound_split_upper (params : RationalAlbedoParameters) (axis : Fin 3)
    (cut leftUpper rightUpper : Rat)
    (left : UniformVisibleAlbedoBound (restrictAlbedoParameter params axis cut true) leftUpper)
    (right : UniformVisibleAlbedoBound (restrictAlbedoParameter params axis cut false) rightUpper) :
    UniformVisibleAlbedoBound params (max leftUpper rightUpper) := by
  intro point hp hmu halpha heta
  have hleft : (leftUpper : ℝ) ≤ ((max leftUpper rightUpper : Rat) : ℝ) := by
    exact_mod_cast le_max_left leftUpper rightUpper
  have hright : (rightUpper : ℝ) ≤ ((max leftUpper rightUpper : Rat) : ℝ) := by
    exact_mod_cast le_max_right leftUpper rightUpper
  rcases le_total (point axis) (cut : ℝ) with hcut | hcut
  · have hmem : ∀ i, (restrictAlbedoParameter params axis cut true i).Contains (point i) := by
      intro i
      by_cases hi : i = axis
      · subst i
        simpa [restrictAlbedoParameter, IntegralBounds.Contains] using ⟨(hp axis).1, hcut⟩
      · simpa [restrictAlbedoParameter, Function.update_of_ne hi] using hp i
    exact (left point hmem hmu halpha heta).trans hleft
  · have hmem : ∀ i, (restrictAlbedoParameter params axis cut false i).Contains (point i) := by
      intro i
      by_cases hi : i = axis
      · subst i
        simpa [restrictAlbedoParameter, IntegralBounds.Contains] using ⟨hcut, (hp axis).2⟩
      · simpa [restrictAlbedoParameter, Function.update_of_ne hi] using hp i
    exact (right point hmem hmu halpha heta).trans hright

theorem uniformVisibleAlbedoBound_of_cached_certificate (params : RationalAlbedoParameters)
    (isotropic : Bool) (tree : CachedAlbedoCertificate params isotropic) (upper : Rat)
    (accepted : checkCachedAlbedoCertificate params isotropic tree upper = true) :
    UniformVisibleAlbedoBound params upper := by
  intro point hp hmu halpha heta
  exact checkCachedAlbedoCertificate_visible_sound params isotropic tree upper accepted
    (point 0) (point 1) (point 2) (hp 0) (hp 1) (hp 2) hmu halpha heta

/-- Bind a subdivided parameter proof to the original installed table endpoints. -/
theorem installedVisibleAlbedoRegion_of_parameter_bound (e j0 j1 i0 i1 : Nat)
    (he : e < 4) (hj0 : 0 < j0) (hi0 : 0 < i0) (hj64 : j1 ≤ 64) (hi64 : i1 ≤ 64)
    (upper : Rat)
    (bound : UniformVisibleAlbedoBound (installedAlbedoRegionParameters e j0 j1 i0 i1) upper)
    (accepted : checkInstalledRegionUpper e j0 j1 i0 i1 upper = true) :
    InstalledVisibleAlbedoRegionBound e j0 j1 i0 i1 := by
  apply installedVisibleAlbedoRegion_of_uniform_bound e j0 j1 i0 i1 he hj0 hi0 hj64 hi64 upper
    _ accepted
  intro mu alpha eta hm ha ht hmu halpha heta
  apply bound ![mu, alpha, eta] _ hmu halpha heta
  intro axis
  fin_cases axis <;> assumption

end MtlxSpec.Certified
