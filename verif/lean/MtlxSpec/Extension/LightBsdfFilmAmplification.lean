import MtlxSpec.Extension.LightBsdfFilmOutput

/-! EXT-SUPPORT: EXT-004 — scattering with a supplied gain bound. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false

/-- SPEC: LightRT spt_kernel.h. Scattering weight with a supplied maximum
gain g. When the device rejects a path the full gain is the radius. -/
def gainWeight (a pdf : B) (g : ℚ) : B :=
  if pdf.v ≤ 0 then ⟨0,g⟩ else
    rnd (a.v/pdf.v) ((a.e + g*pdf.e)/|pdf.v|)

theorem gainWeight_one (a pdf : B) : gainWeight a pdf 1 = boundedWeight a pdf := by
  simp [gainWeight, boundedWeight, B.ratio]

theorem gainWeight_ok {a pdf : B} {A P : ℝ} {g : ℚ}
    (ha : a.covers A) (hp : pdf.covers P) (hn : 0 ≤ A) (hd : 0 ≤ P)
    (hg : 0 ≤ (g:ℝ)) (hb : A ≤ g*P) :
    (gainWeight a pdf g).covers (A/P) := by
  have hz : |A/P| ≤ (g:ℝ) := by
    rw [abs_of_nonneg (div_nonneg hn hd)]
    rcases hd.eq_or_lt with h|h
    · rw [← h, div_zero]; exact hg
    exact (div_le_iff₀ h).mpr hb
  unfold gainWeight
  split
  · simpa [B.covers] using hz
  next ne =>
    have h : (pdf.v:ℝ) ≠ 0 := by exact_mod_cast (lt_of_not_ge ne).ne'
    have he : A/P * P = A := by
      by_cases h0 : P = 0
      · rw [h0,mul_zero] at hb
        rw [h0,mul_zero]; exact le_antisymm hn hb
      exact div_mul_cancel₀ _ h0
    apply rnd_covers
    push_cast
    rw [div_sub' h,abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    rw [show (a.v:ℝ) - pdf.v*(A/P) = (a.v-A) - (A/P)*(pdf.v-P) by
      rw [mul_sub, he]; ring]
    refine (abs_sub _ _).trans (add_le_add ha ?_)
    rw [abs_mul]
    exact mul_le_mul hz hp (abs_nonneg _) hg

/-- SPEC: LightRT spt_kernel.h spt_cmf. One component in a selected
5 nm cell, with the endpoint represented by t = 1 in cell 79. -/
def cmfCell (a b t : B) := (a.mul ((point 1).sub t)).add (b.mul t)

theorem cmfCell_ok {a b t : B} {A B' T : ℝ}
    (ha : a.covers A) (hb : b.covers B') (ht : t.covers T) :
    (cmfCell a b t).covers (A*(1-T)+B'*T) := by
  have one : (point 1).covers 1 := by simpa using point_covers 1
  exact (ha.mul (one.sub ht)).add (hb.mul ht)

-- Each partner is supplied before applying its own scattering weight.
theorem gain_flight {a pdf b c d u v w : B} {A P H C D U V W : ℝ} {k : ℕ} {g : ℚ}
    (ha : a.covers A) (hp : pdf.covers P) (hn : 0 ≤ A) (hd : 0 ≤ P)
    (hg : 0 ≤ (g:ℝ)) (hb : A ≤ g*P)
    (h1 : b.covers H) (h2 : c.covers C) (h3 : d.covers D)
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W) (hk : k < 16777216) :
    Flight.valid ⟨gainWeight a pdf g,b.mul u,c.mul v,d.mul w,k⟩ ⟨A/P,H*U,C*V,D*W,k⟩ :=
  ⟨gainWeight_ok ha hp hn hd hg hb,div_nonneg hn hd,h1.mul hu,h2.mul hv,h3.mul hw,rfl,hk⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
