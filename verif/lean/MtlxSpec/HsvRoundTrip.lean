import MtlxSpec.Ops

/-!
# HSV round trip
SPEC: MaterialX.StandardNodes.md L1663-1681

`hsv_roundtrip` proves that `hsvtorgb ∘ rgbtohsv` is the identity on every RGB triple whose
saturation reaches the reference's grey threshold `1/10000`. The proof needs no sign or
range assumption on the channels. `hsv_roundtrip_grey` (in `Ops`) covers exact greys.
`hsv_roundtrip_below_threshold` shows that the threshold is a real exception: a colour
with positive saturation below `1/10000` comes back as the grey of its value.
-/
namespace MtlxSpec

/-- `hsvtorgb` on a hue in `[0, 1)` in sector `k = ⌊6h⌋`. -/
theorem hsvtorgb_sector (h s v : ℚ) (hs : 1 / 10000 ≤ s) (h0 : 0 ≤ h) (h1 : h < 1)
    (k : ℤ) (hk : ⌊6 * h⌋ = k) :
    hsvtorgb [h, s, v] = some (
      let f := 6 * h - k
      let p := v * (1 - s)
      let q := v * (1 - s * f)
      let t := v * (1 - s * (1 - f))
      if k = 0 then [v, t, p] else if k = 1 then [q, v, p]
        else if k = 2 then [p, v, t] else if k = 3 then [p, q, v]
        else if k = 4 then [t, p, v] else [v, p, q]) := by
  have hfl : ⌊h⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
  have hns : ¬ s < 1 / 10000 := not_lt.mpr hs
  simp only [hsvtorgb, hns, ↓reduceIte, floorQ, hfl, Int.cast_zero, sub_zero, hk,
    List.append_nil]

private theorem floor_of (x : ℚ) (k : ℤ) (h0 : (k : ℚ) ≤ x) (h1 : x < k + 1) : ⌊x⌋ = k :=
  Int.floor_eq_iff.mpr ⟨h0, h1⟩

/-- SPEC: MaterialX.StandardNodes.md L1663-1681.
Converting to HSV and back returns the input exactly whenever the saturation is at least
the reference's grey threshold `1/10000`. -/
theorem hsv_roundtrip (r g b : ℚ)
    (hs : 1 / 10000 ≤ (max r (max g b) - min r (min g b)) / max r (max g b)) :
    (rgbtohsv [r, g, b]).bind hsvtorgb = some [r, g, b] := by
  set mx := max r (max g b) with hmx
  set mn := min r (min g b) with hmn
  have hmxpos : 0 < mx := by
    by_contra hc
    push Not at hc
    have : mn ≤ mx := le_trans (min_le_left _ _) (le_max_left _ _)
    have : (mx - mn) / mx ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hδ : 0 < mx - mn := by
    by_contra hc
    push Not at hc
    have : (mx - mn) / mx ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hmxpos.le
    linarith
  set δ := mx - mn with hδdef
  set s := δ / mx with hsdef
  have hspos : ¬ s ≤ 0 := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  have hmxne : mx ≠ 0 := hmxpos.ne'
  have hδne' : mx - mn ≠ 0 := hδne
  -- saturation times value recovers δ
  have hsv : mx * s = δ := by rw [hsdef]; field_simp
  have hrm : r ≤ mx := le_max_left _ _
  have hgm : g ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbm : b ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
  have hrn : mn ≤ r := min_le_left _ _
  have hgn : mn ≤ g := le_trans (min_le_right _ _) (min_le_left _ _)
  have hbn : mn ≤ b := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmax3 : mx = r ∨ mx = g ∨ mx = b := by
    rcases le_total g b with h | h
    · rw [hmx, max_eq_right h]; rcases le_total r b with h' | h'
      · right; right; exact max_eq_right h'
      · left; exact max_eq_left h'
    · rw [hmx, max_eq_left h]; rcases le_total r g with h' | h'
      · right; left; exact max_eq_right h'
      · left; exact max_eq_left h'
  have hmin3 : mn = r ∨ mn = g ∨ mn = b := by
    rcases le_total g b with h | h
    · rw [hmn, min_eq_left h]; rcases le_total r g with h' | h'
      · left; exact min_eq_left h'
      · right; left; exact min_eq_right h'
    · rw [hmn, min_eq_right h]; rcases le_total r b with h' | h'
      · left; exact min_eq_left h'
      · right; right; exact min_eq_right h'
  have hconv : rgbtohsv [r, g, b] = some [
      (let h0 := if mx ≤ r then (g - b) / δ else if mx ≤ g then 2 + (b - r) / δ
                  else 4 + (r - g) / δ
       if h0 / 6 < 0 then h0 / 6 + 1 else h0 / 6), s, mx] := by
    simp only [rgbtohsv, ← hmx, ← hmn, ← hδdef, hmxpos, ↓reduceIte, ← hsdef, hspos,
      List.append_nil]
  rw [hconv, Option.bind_some]
  have hs' : 1 / 10000 ≤ s := hs
  -- the three channels in terms of (mx, mn, δ)
  have hp : mx * (1 - s) = mn := by rw [mul_sub, mul_one, hsv, hδdef]; ring
  by_cases hr : mx ≤ r
  · have hreq : r = mx := le_antisymm hrm hr
    simp only [hr, ↓reduceIte]
    rcases le_or_gt b g with hbg | hgb
    · -- sector 0 (or 1 when g = mx)
      have hbmin : mn = b := by
        rcases hmin3 with h | h | h
        · exfalso; linarith [hδ, hδdef, hreq, h]
        · linarith
        · exact h
      have hq0 : 0 ≤ (g - b) / δ := div_nonneg (by linarith) hδ.le
      have hq1 : (g - b) / δ ≤ 1 := by
        rw [div_le_one hδ]; linarith
      have hn : ¬ (g - b) / δ / 6 < 0 := by
        push Not; positivity
      simp only [hn, ↓reduceIte]
      have hh0 : 0 ≤ (g - b) / δ / 6 := by positivity
      have hh1 : (g - b) / δ / 6 < 1 := by linarith
      rcases lt_or_eq_of_le hgm with hglt | hgeq
      · have hk : ⌊6 * ((g - b) / δ / 6)⌋ = 0 := by
          apply floor_of <;> push_cast
          · linarith
          · have : (g - b) / δ < 1 := by rw [div_lt_one hδ]; linarith
            linarith
        rw [hsvtorgb_sector _ s mx hs' hh0 hh1 0 hk]
        simp only [↓reduceIte, Int.cast_zero, sub_zero]
        congr 1
        refine List.ext_get (by simp) (fun i _ _ => ?_)
        match i with
        | 0 => simp [hreq]
        | 1 =>
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hsdef]
          field_simp
          rw [hδdef, hbmin]
          ring
        | 2 => simp [hp, hbmin]
      · have hk : ⌊6 * ((g - b) / δ / 6)⌋ = 1 := by
          apply floor_of <;> push_cast
          · have : (g - b) / δ = 1 := by
              rw [div_eq_one_iff_eq hδne, hδdef, hbmin, hgeq]
            linarith
          · linarith
        rw [hsvtorgb_sector _ s mx hs' hh0 hh1 1 hk]
        simp only [one_ne_zero, ↓reduceIte, Int.cast_one]
        have hgb1 : (g - b) / δ = 1 := by rw [div_eq_one_iff_eq hδne, hδdef, hbmin, hgeq]
        have : 6 * ((g - b) / δ / 6) - 1 = 0 := by rw [hgb1]; ring
        rw [this]
        simp [hp, hbmin, hreq, hgeq]
    · -- sector 5
      have hgmin : mn = g := by
        rcases hmin3 with h | h | h
        · linarith [hgn]
        · exact h
        · linarith [hgn]
      have hq0 : -1 ≤ (g - b) / δ := by
        rw [le_div_iff₀ hδ]; linarith
      have hq1 : (g - b) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
      have hn : (g - b) / δ / 6 < 0 := by linarith
      simp only [hn, ↓reduceIte]
      have hh0 : 0 ≤ (g - b) / δ / 6 + 1 := by linarith
      have hh1 : (g - b) / δ / 6 + 1 < 1 := by linarith
      have hk : ⌊6 * ((g - b) / δ / 6 + 1)⌋ = 5 := by
        apply floor_of <;> push_cast <;> linarith
      rw [hsvtorgb_sector _ s mx hs' hh0 hh1 5 hk]
      simp only [show (5 : ℤ) ≠ 0 by decide, show (5 : ℤ) ≠ 1 by decide,
        show (5 : ℤ) ≠ 2 by decide, show (5 : ℤ) ≠ 3 by decide, show (5 : ℤ) ≠ 4 by decide,
        ↓reduceIte, Int.cast_ofNat]
      congr 1
      refine List.ext_get (by simp) (fun i _ _ => ?_)
      match i with
      | 0 => simp [hreq]
      | 1 => simp [hp, hgmin]
      | 2 =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hsdef]
        field_simp
        rw [hδdef, hgmin]
        ring
  · have hrlt : r < mx := lt_of_not_ge hr
    simp only [hr, ↓reduceIte]
    by_cases hg : mx ≤ g
    · have hgeq : g = mx := le_antisymm hgm hg
      simp only [hg, ↓reduceIte]
      have hq0 : -1 < (b - r) / δ := by
        rw [lt_div_iff₀ hδ]; linarith
      have hq1 : (b - r) / δ ≤ 1 := by
        rw [div_le_iff₀ hδ]; linarith
      have hn : ¬ (2 + (b - r) / δ) / 6 < 0 := by push Not; linarith
      simp only [hn, ↓reduceIte]
      have hh0 : 0 ≤ (2 + (b - r) / δ) / 6 := by linarith
      have hh1 : (2 + (b - r) / δ) / 6 < 1 := by linarith
      rcases lt_or_ge b r with hbr | hrb
      · -- sector 1: b is the minimum
        have hbmin : mn = b := by
          rcases hmin3 with h | h | h
          · linarith [hbn]
          · linarith [hbn, hδ, hδdef, hgeq]
          · exact h
        have hk : ⌊6 * ((2 + (b - r) / δ) / 6)⌋ = 1 := by
          have : (b - r) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
          apply floor_of <;> push_cast <;> linarith
        rw [hsvtorgb_sector _ s mx hs' hh0 hh1 1 hk]
        simp only [one_ne_zero, ↓reduceIte, Int.cast_one]
        congr 1
        refine List.ext_get (by simp) (fun i _ _ => ?_)
        match i with
        | 0 =>
          simp only [List.get_eq_getElem, List.getElem_cons_zero]
          rw [hsdef]
          field_simp
          rw [hδdef, hbmin]
          ring
        | 1 => simp [hgeq]
        | 2 => simp [hp, hbmin]
      · -- sector 2 or 3: r is the minimum
        have hrmin : mn = r := by
          rcases hmin3 with h | h | h
          · exact h
          · linarith [hrn, hδ, hδdef, hgeq]
          · linarith [hrn]
        rcases lt_or_eq_of_le hbm with hblt | hbeq
        · have hk : ⌊6 * ((2 + (b - r) / δ) / 6)⌋ = 2 := by
            have h0 : 0 ≤ (b - r) / δ := div_nonneg (by linarith) hδ.le
            have h1 : (b - r) / δ < 1 := by rw [div_lt_one hδ]; linarith
            apply floor_of <;> push_cast <;> linarith
          rw [hsvtorgb_sector _ s mx hs' hh0 hh1 2 hk]
          simp only [show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte,
            Int.cast_ofNat]
          congr 1
          refine List.ext_get (by simp) (fun i _ _ => ?_)
          match i with
          | 0 => simp [hp, hrmin]
          | 1 => simp [hgeq]
          | 2 =>
            simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hsdef]
            field_simp
            rw [hδdef, hrmin]
            ring
        · have hbr1 : (b - r) / δ = 1 := by rw [div_eq_one_iff_eq hδne, hδdef, hrmin, hbeq]
          have hk : ⌊6 * ((2 + (b - r) / δ) / 6)⌋ = 3 := by
            apply floor_of <;> push_cast <;> linarith
          rw [hsvtorgb_sector _ s mx hs' hh0 hh1 3 hk]
          simp only [show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
            show (3 : ℤ) ≠ 2 by decide, ↓reduceIte, Int.cast_ofNat]
          have : 6 * ((2 + (b - r) / δ) / 6) - 3 = 0 := by rw [hbr1]; ring
          rw [this]
          simp [hp, hrmin, hgeq, hbeq]
    · have hglt : g < mx := lt_of_not_ge hg
      simp only [hg, ↓reduceIte]
      have hbeq : b = mx := by
        rcases hmax3 with h | h | h
        · exact absurd h.symm (ne_of_lt hrlt).symm.symm
        · exact absurd h.symm (ne_of_lt hglt).symm.symm
        · exact h.symm
      have hq0 : -1 < (r - g) / δ := by
        rw [lt_div_iff₀ hδ]
        rcases hmin3 with h | h | h <;> linarith
      have hq1 : (r - g) / δ < 1 := by
        rw [div_lt_iff₀ hδ]
        rcases hmin3 with h | h | h <;> linarith
      have hn : ¬ (4 + (r - g) / δ) / 6 < 0 := by push Not; linarith
      simp only [hn, ↓reduceIte]
      have hh0 : 0 ≤ (4 + (r - g) / δ) / 6 := by linarith
      have hh1 : (4 + (r - g) / δ) / 6 < 1 := by linarith
      rcases lt_or_ge r g with hrg | hgr
      · -- sector 3: r is the minimum
        have hrmin : mn = r := by
          rcases hmin3 with h | h | h
          · exact h
          · linarith [hrn]
          · linarith [hδ, hδdef, hbeq, hrn]
        have hk : ⌊6 * ((4 + (r - g) / δ) / 6)⌋ = 3 := by
          have : (r - g) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
          apply floor_of <;> push_cast <;> linarith
        rw [hsvtorgb_sector _ s mx hs' hh0 hh1 3 hk]
        simp only [show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
          show (3 : ℤ) ≠ 2 by decide, ↓reduceIte, Int.cast_ofNat]
        congr 1
        refine List.ext_get (by simp) (fun i _ _ => ?_)
        match i with
        | 0 => simp [hp, hrmin]
        | 1 =>
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hsdef]
          field_simp
          rw [hδdef, hrmin]
          ring
        | 2 => simp [hbeq]
      · -- sector 4: g is the minimum
        have hgmin : mn = g := by
          rcases hmin3 with h | h | h
          · linarith [hgn]
          · exact h
          · linarith [hδ, hδdef, hbeq, hgn]
        have hk : ⌊6 * ((4 + (r - g) / δ) / 6)⌋ = 4 := by
          have : 0 ≤ (r - g) / δ := div_nonneg (by linarith) hδ.le
          apply floor_of <;> push_cast <;> linarith
        rw [hsvtorgb_sector _ s mx hs' hh0 hh1 4 hk]
        simp only [show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ 1 by decide,
          show (4 : ℤ) ≠ 2 by decide, show (4 : ℤ) ≠ 3 by decide, ↓reduceIte, Int.cast_ofNat]
        congr 1
        refine List.ext_get (by simp) (fun i _ _ => ?_)
        match i with
        | 0 =>
          simp only [List.get_eq_getElem, List.getElem_cons_zero]
          rw [hsdef]
          field_simp
          rw [hδdef, hgmin]
          ring
        | 1 => simp [hp, hgmin]
        | 2 => simp [hbeq]

/-- The grey threshold is a genuine exception: `(1, 1, 0.99999)` has saturation `10⁻⁵`, below
`1/10000`, and comes back as the grey `(1, 1, 1)`. -/
theorem hsv_roundtrip_below_threshold :
    (rgbtohsv [1, 1, 99999 / 100000]).bind hsvtorgb = some [1, 1, 1] := by
  decide +kernel

end MtlxSpec
