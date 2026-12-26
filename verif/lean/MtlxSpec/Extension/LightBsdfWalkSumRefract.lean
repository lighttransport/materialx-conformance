import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MtlxSpec.Extension.LightBsdfWalkReverse

/-! EXT-SUPPORT: EXT-003 — reciprocity of the walk with refraction, summed over every number of
bounces.

A path is its directions `a, x₁ … x_m, b` and the height `u ∈ (0, 1)` of each of its `m + 1`
collisions, in the coordinates of the side it arrives on. A direction carries the side it travels
in; a collision refracts when the sides of its two directions differ. A refracting collision is
measured in `du` with density `1 / u`, a reflecting one in `du / u`, and after a refraction the walk
continues at `1 - u`. Read backwards, a refracting collision has height `1 - u` and the others keep
`u`; both maps preserve their measure (`heights_reverse`).

`bsdf_reciprocal`, `total_reciprocal`: `n_b² f(-b, -a) = n_a² f(a, b)`. The direction factor is the
one of `LightBsdfWalkPath`: a kernel with `K (-y) (-x) = K x y`, `n²` for every direction after the
first, over all cosines. The direction measure is any σ-finite one that `w ↦ -w` preserves.

Not here: that the sampler has these densities (`LightBsdfWalkDielectric`), a bounce cap beyond
the termwise statement, rounding. -/

namespace MtlxSpec.LightBsdf.WalkSumRefract
open MeasureTheory Real Set WalkReverse
open scoped ENNReal

variable {α : Type*}

/-- SPEC: MaterialX.PBRSpec.md L375-389. Height density of a path from log-height `a` to log-height
`g`. -/
noncomputable def heights (dir : α → Dir) (side : α → Bool) (g : ℝ) : ℝ → List α → List ℝ → ℝ
  | a, w :: w' :: ws, u :: us =>
    attn (dir w) a (log u) *
      (if side w = side w' then heights dir side g (log u) (w' :: ws) us
       else u⁻¹ * heights dir side g (log (1 - u)) (w' :: ws) us)
  | a, [w], [] => attn (dir w) a g
  | _, _, _ => 0

/-- SPEC: MaterialX.PBRSpec.md L375-389. The heights as the reversed path records them, still in
forward order. -/
noncomputable def flips (side : α → Bool) : List α → List ℝ → List ℝ
  | w :: w' :: ws, u :: us => (if side w = side w' then u else 1 - u) :: flips side (w' :: ws) us
  | _, _ => []

private theorem heights_snoc (dir : α → Dir) (side : α → Bool) (g u : ℝ) (x y : α) (ws : List α)
    (us : List ℝ) (a : ℝ) (hl : ws.length = us.length) :
    heights dir side g a (ws ++ [x, y]) (us ++ [u]) =
      heights dir side (log u) a (ws ++ [x]) us *
        (if side x = side y then attn (dir y) (log u) g
         else u⁻¹ * attn (dir y) (log (1 - u)) g) := by
  induction us generalizing ws a with
  | nil =>
    obtain rfl : ws = [] := List.length_eq_zero_iff.1 hl
    simp [heights]
  | cons k us ih =>
    match ws, hl with
    | [w], hl =>
      obtain rfl : us = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
      simp only [List.cons_append, List.nil_append, heights]
      split_ifs <;> ring
    | w :: w' :: ws, hl =>
      have hl' : (w' :: ws).length = us.length := by simpa using hl
      simp only [List.cons_append, heights]
      have h1 := ih (w' :: ws) (log k) hl'
      have h2 := ih (w' :: ws) (log (1 - k)) hl'
      simp only [List.cons_append] at h1 h2
      rw [h1, h2]
      split_ifs <;> ring

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Heights of one path, read backwards.** -/
theorem heights_reverse (dir : α → Dir) (side : α → Bool) (neg : α → α)
    (hdir : ∀ w, dir (neg w) = (dir w).rev) (hside : ∀ w, side (neg w) = side w) (us : List ℝ)
    (ws : List α) (a : ℝ) (hl : ws.length = us.length + 1) (hu : ∀ u ∈ us, 0 < u ∧ u < 1) :
    heights dir side a 0 (ws.reverse.map neg) (flips side ws us).reverse =
      heights dir side 0 a ws us * exp a := by
  induction us generalizing ws a with
  | nil =>
    match ws, hl with
    | [w], _ =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
        flips, heights]
      rw [hdir, attn_rev]; simp
  | cons u us ih =>
    match ws, hl with
    | w :: w' :: ws, hl =>
      have hl' : (w' :: ws).length = us.length + 1 := by simpa using hl
      obtain ⟨h0, h1⟩ := hu u (by simp)
      have hu' : ∀ v ∈ us, 0 < v ∧ v < 1 := fun v hv => hu v (by simp [hv])
      have hlen : ∀ (us : List ℝ) (ws : List α), ws.length = us.length + 1 →
          (flips side ws us).length = us.length := by
        intro us
        induction us with
        | nil => intro ws h; match ws, h with
          | [_], _ => rfl
        | cons v us ih =>
          intro ws h
          match ws, h with
          | p :: q :: r, h => simp [flips, ih (q :: r) (by simpa using h)]
      have e1 : (w :: w' :: ws).reverse.map neg = ws.reverse.map neg ++ [neg w', neg w] := by simp
      have e2 : (w' :: ws).reverse.map neg = ws.reverse.map neg ++ [neg w'] := by simp
      have e3 : (flips side (w :: w' :: ws) (u :: us)).reverse =
          (flips side (w' :: ws) us).reverse ++ [if side w = side w' then u else 1 - u] := by
        simp [flips]
      rw [e1, e3, heights_snoc dir side a _ (neg w') (neg w) _ _ 0
        (by simp [hlen us (w' :: ws) hl']; simpa using hl'), ← e2, hside, hside]
      have ha : attn (dir (neg w)) (log u) a = attn (dir w) a (log u) * exp (a - log u) := by
        rw [hdir, attn_rev]
      conv_rhs => rw [heights]
      by_cases hs : side w = side w'
      · rw [if_pos hs, if_pos hs, if_pos hs.symm, ih (w' :: ws) (log u) hl' hu', ha, exp_sub]
        field_simp
      · have hu1 : 0 < 1 - u := by linarith
        rw [if_neg hs, if_neg hs, if_neg (Ne.symm hs), ih (w' :: ws) (log (1 - u)) hl' hu',
          sub_sub_cancel, ha, exp_sub, exp_log h0, exp_log hu1]
        field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. One kernel value per collision. -/
noncomputable def kernels (K : α → α → ℝ) : List α → ℝ
  | x :: y :: l => K x y * kernels K (y :: l)
  | _ => 1

private theorem kernels_snoc (K : α → α → ℝ) (l : List α) (x y : α) :
    kernels K (l ++ [x, y]) = kernels K (l ++ [x]) * K x y := by
  induction l with
  | nil => simp [kernels]
  | cons z l ih =>
    cases l with
    | nil => simp [kernels]
    | cons u l =>
      simp only [List.cons_append, kernels] at ih ⊢
      rw [ih, mul_assoc]

private theorem kernels_reverse (K : α → α → ℝ) (neg : α → α)
    (hK : ∀ x y, K (neg y) (neg x) = K x y) (l : List α) :
    kernels K (l.reverse.map neg) = kernels K l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have e : (x :: y :: l).reverse.map neg = l.reverse.map neg ++ [neg y, neg x] := by simp
      have e' : (y :: l).reverse.map neg = l.reverse.map neg ++ [neg y] := by simp
      rw [e, kernels_snoc, ← e', ih, hK]
      simp [kernels, mul_comm]

/-- SPEC: MaterialX.PBRSpec.md L375-389. Density of one path per projected cosine of its last
direction. -/
noncomputable def density (dir : α → Dir) (side : α → Bool) (K : α → α → ℝ) (n z : α → ℝ)
    (ws : List α) (us : List ℝ) : ℝ :=
  heights dir side 0 0 ws us * kernels K ws * (ws.tail.map fun w => n w ^ 2).prod / (ws.map z).prod

/-- SPEC: MaterialX.PBRSpec.md L375-389. **One path** satisfies `n_b² f' = n_a² f`. -/
theorem density_reverse (dir : α → Dir) (side : α → Bool) (neg : α → α) (K : α → α → ℝ)
    (n z : α → ℝ) (hdir : ∀ w, dir (neg w) = (dir w).rev) (hside : ∀ w, side (neg w) = side w)
    (hK : ∀ x y, K (neg y) (neg x) = K x y) (hn : ∀ w, n (neg w) = n w) (hz : ∀ w, z (neg w) = z w)
    (a b : α) (xs : List α) (us : List ℝ) (hl : (a :: (xs ++ [b])).length = us.length + 1)
    (hu : ∀ u ∈ us, 0 < u ∧ u < 1) :
    n b ^ 2 * density dir side K n z ((a :: (xs ++ [b])).reverse.map neg)
        (flips side (a :: (xs ++ [b])) us).reverse =
      n a ^ 2 * density dir side K n z (a :: (xs ++ [b])) us := by
  unfold density
  rw [heights_reverse dir side neg hdir hside us _ 0 hl hu, kernels_reverse K neg hK, exp_zero,
    mul_one]
  have hz' : (((a :: (xs ++ [b])).reverse.map neg).map z).prod = ((a :: (xs ++ [b])).map z).prod := by
    rw [List.map_map, show z ∘ neg = z from funext hz, List.map_reverse, List.prod_reverse]
  have hn' : (((a :: (xs ++ [b])).reverse.map neg).tail.map fun w => n w ^ 2).prod =
      (xs.map fun w => n w ^ 2).prod * n a ^ 2 := by
    have e : ((a :: (xs ++ [b])).reverse.map neg).tail = xs.reverse.map neg ++ [neg a] := by simp
    rw [e, List.map_append, List.prod_append, List.map_map,
      show ((fun w => n w ^ 2) ∘ neg) = fun w => n w ^ 2 from funext fun w => by simp [hn],
      List.map_reverse, List.prod_reverse]
    simp [hn]
  rw [hz', hn']
  simp only [List.tail_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  ring

/-- SPEC: MaterialX.PBRSpec.md L375-389. Height measure of a collision: `du` if it refracts,
`du / u` if it reflects. -/
noncomputable def nu (same : Bool) : Measure ℝ :=
  if same then (volume.restrict (Ioo 0 1)).withDensity fun u => ENNReal.ofReal u⁻¹
  else volume.restrict (Ioo 0 1)

instance (same : Bool) : SigmaFinite (nu same) := by
  unfold nu
  split_ifs
  · exact SigmaFinite.withDensity_of_ne_top (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  · infer_instance

private theorem nu_mem (same : Bool) : ∀ᵐ u ∂nu same, u ∈ Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  unfold nu
  split_ifs
  · exact (withDensity_absolutelyContinuous _ _).ae_le h
  · exact h

/-- `u ↦ u` or `u ↦ 1 - u`, as the collision reflects or refracts. -/
private noncomputable def sigma : Bool → ℝ ≃ᵐ ℝ
  | true => MeasurableEquiv.refl ℝ
  | false => (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv

private theorem sigma_preserving (same : Bool) :
    MeasurePreserving (sigma same) (nu same) (nu same) := by
  cases same
  · have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    have e : (fun u : ℝ => 1 - u) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨x, y⟩ <;> constructor <;>
        linarith
    rw [e] at h
    exact h
  · exact MeasurePreserving.id _

/-- Directions of a path with `m + 1` collisions. -/
private def path {m : ℕ} (a b : α) (x : Fin m → α) : List α := a :: (List.ofFn x ++ [b])

private def same (side : α → Bool) {m : ℕ} (a b : α) (x : Fin m → α) (i : Fin (m + 1)) : Bool :=
  side ((path a b x)[i.val]'(by simp [path] <;> omega)) ==
    side ((path a b x)[i.val + 1]'(by simp [path] <;> omega))

/-- SPEC: MaterialX.PBRSpec.md L375-389. The part of the BSDF with `m + 1` bounces. -/
noncomputable def bsdf [MeasurableSpace α] (μ : Measure α) (dir : α → Dir) (side : α → Bool)
    (K : α → α → ℝ) (n z : α → ℝ) (m : ℕ) (a b : α) : ℝ≥0∞ :=
  ∫⁻ x : Fin m → α, (∫⁻ u : Fin (m + 1) → ℝ,
      ENNReal.ofReal (density dir side K n z (a :: (List.ofFn x ++ [b])) (List.ofFn u))
    ∂Measure.pi fun i => nu (side ((a :: (List.ofFn x ++ [b]))[i.val]'(by simp <;> omega)) ==
      side ((a :: (List.ofFn x ++ [b]))[i.val + 1]'(by simp <;> omega))))
    ∂Measure.pi fun _ => μ

private theorem ofFn_rev {β : Type*} {n : ℕ} (f : Fin n → β) :
    (List.ofFn fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp [Fin.rev]
    omega

private theorem flips_length (side : α → Bool) (us : List ℝ) (ws : List α)
    (h : ws.length = us.length + 1) : (flips side ws us).length = us.length := by
  induction us generalizing ws with
  | nil => match ws, h with
    | [_], _ => rfl
  | cons v us ih =>
    match ws, h with
    | p :: q :: r, h => simp [flips, ih (q :: r) (by simpa using h)]

private theorem flips_get (side : α → Bool) (us : List ℝ) (ws : List α)
    (h : ws.length = us.length + 1) (i : ℕ) (hi : i < us.length) :
    (flips side ws us)[i]'(by rw [flips_length side us ws h]; exact hi) =
      if side (ws[i]'(by omega)) = side (ws[i + 1]'(by omega)) then us[i] else 1 - us[i] := by
  induction us generalizing ws i with
  | nil => simp at hi
  | cons v us ih =>
    match ws, h with
    | p :: q :: r, h =>
      cases i with
      | zero => simp [flips]
      | succ i =>
        simpa [flips] using ih (q :: r) (by simpa using h) i (by simpa using hi)

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Reciprocity with refraction at every bounce count.** -/
theorem bsdf_reciprocal [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (dir : α → Dir)
    (side : α → Bool) (neg : α ≃ᵐ α) (K : α → α → ℝ) (n z : α → ℝ)
    (hμ : MeasurePreserving neg μ μ) (hdir : ∀ w, dir (neg w) = (dir w).rev)
    (hside : ∀ w, side (neg w) = side w) (hK : ∀ x y, K (neg y) (neg x) = K x y)
    (hn : ∀ w, n (neg w) = n w) (hz : ∀ w, z (neg w) = z w) (m : ℕ) (a b : α) :
    ENNReal.ofReal (n b ^ 2) * bsdf μ dir side K n z m (neg b) (neg a) =
      ENNReal.ofReal (n a ^ 2) * bsdf μ dir side K n z m a b := by
  let ex : (Fin m → α) ≃ᵐ (Fin m → α) :=
    (MeasurableEquiv.piCongrRight fun _ => neg).trans
      (MeasurableEquiv.piCongrLeft (fun _ => α) Fin.revPerm)
  have hex : MeasurePreserving ex (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin m => μ) Fin.revPerm).comp
      (measurePreserving_pi (fun _ => μ) (fun _ => μ) fun _ => hμ)
  have hx : ∀ x, ex x = fun i => neg (x i.rev) := by
    intro x
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => α) Fin.revPerm
      (fun j => neg (x j)) i.rev
    simp only [Fin.revPerm_apply, Fin.rev_rev] at this
    exact this
  have hpath : ∀ x, path (neg b) (neg a) (ex x) = (path a b x).reverse.map neg := by
    intro x
    have : (List.ofFn fun i => neg (x i)) = (List.ofFn x).map neg := by rw [List.map_ofFn]; rfl
    unfold path
    rw [hx, ofFn_rev fun i => neg (x i), this]
    simp
  have key : ∀ (c d : α), bsdf μ dir side K n z m c d =
      ∫⁻ x : Fin m → α, (∫⁻ u : Fin (m + 1) → ℝ,
        ENNReal.ofReal (density dir side K n z (path c d x) (List.ofFn u))
        ∂Measure.pi fun i => nu (same side c d x i)) ∂Measure.pi fun _ => μ := fun _ _ => rfl
  rw [key, key, ← hex.lintegral_comp_emb ex.measurableEmbedding,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hlen : (path a b x).length = m + 2 := by simp [path]
  have hsame : ∀ i, same side (neg b) (neg a) (ex x) i = same side a b x i.rev := by
    intro i
    unfold same
    simp only [hpath, List.getElem_map, List.getElem_reverse, hside, hlen, Fin.val_rev]
    have h1 : m + 2 - 1 - i.val = m + 1 - (i.val + 1) + 1 := by omega
    have h2 : m + 2 - 1 - (i.val + 1) = m + 1 - (i.val + 1) := by omega
    simp only [h1, h2]
    exact Bool.beq_comm
  -- the reversed heights as a measure-preserving equivalence
  let c := same side a b x
  let e1 : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) Fin.revPerm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrRight fun i => sigma (c i.rev)
  have h1 : MeasurePreserving e1 (Measure.pi fun i => nu (c i))
      (Measure.pi fun i => nu (c i.rev)) := by
    have := measurePreserving_piCongrLeft (fun i : Fin (m + 1) => nu (c i.rev)) Fin.revPerm
    simpa [Fin.revPerm_apply] using this
  have h2 : MeasurePreserving e2 (Measure.pi fun i => nu (c i.rev))
      (Measure.pi fun i => nu (c i.rev)) :=
    measurePreserving_pi _ _ fun i => sigma_preserving (c i.rev)
  have het := h2.comp h1
  have hmeas : (Measure.pi fun i => nu (same side (neg b) (neg a) (ex x) i)) =
      Measure.pi fun i => nu (c i.rev) := by
    simp only [hsame]; rfl
  rw [hmeas, ← het.lintegral_comp_emb (e1.trans e2).measurableEmbedding,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ u ∂Measure.pi fun i => nu (c i), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae).eventually (nu_mem (c i))
  filter_upwards [hae] with u hu
  have hl : (path a b x).length = (List.ofFn u).length + 1 := by simp [hlen]
  have ht : List.ofFn ((e2 ∘ e1) u) = (flips side (path a b x) (List.ofFn u)).reverse := by
    have hf : flips side (path a b x) (List.ofFn u) =
        List.ofFn fun i => sigma (c i) (u i) := by
      apply List.ext_getElem
      · rw [flips_length side _ _ hl]; simp
      · intro i h3 h4
        have hi : i < m + 1 := by simpa using h4
        rw [flips_get side _ _ hl i (by simpa using hi)]
        simp only [List.getElem_ofFn]
        have hc : c ⟨i, hi⟩ = (side ((path a b x)[i]'(by omega)) ==
            side ((path a b x)[i + 1]'(by omega))) := rfl
        rw [hc]
        by_cases hs : side ((path a b x)[i]'(by omega)) = side ((path a b x)[i + 1]'(by omega))
        · rw [if_pos hs, beq_iff_eq.2 hs]; rfl
        · rw [if_neg hs, beq_eq_false_iff_ne.2 hs]; rfl
    rw [hf, ← ofFn_rev fun i => sigma (c i) (u i)]
    refine congrArg List.ofFn (funext fun i => ?_)
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + 1) => ℝ) Fin.revPerm
      u i.rev
    simp only [Fin.revPerm_apply, Fin.rev_rev] at this
    change sigma (c i.rev) (e1 u i) = sigma (c i.rev) (u i.rev)
    exact congrArg _ this
  have h := density_reverse dir side neg K n z hdir hside hK hn hz a b (List.ofFn x) (List.ofFn u) hl
    (fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact hu i)
  change ENNReal.ofReal (n b ^ 2) *
      ENNReal.ofReal (density dir side K n z (path (neg b) (neg a) (ex x))
        (List.ofFn ((e2 ∘ e1) u))) =
    ENNReal.ofReal (n a ^ 2) * ENNReal.ofReal (density dir side K n z (path a b x) (List.ofFn u))
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ht, hpath]
  exact congrArg _ h

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The walk is reciprocal**, summed over every number of
bounces. -/
theorem total_reciprocal [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (dir : α → Dir)
    (side : α → Bool) (neg : α ≃ᵐ α) (K : α → α → ℝ) (n z : α → ℝ)
    (hμ : MeasurePreserving neg μ μ) (hdir : ∀ w, dir (neg w) = (dir w).rev)
    (hside : ∀ w, side (neg w) = side w) (hK : ∀ x y, K (neg y) (neg x) = K x y)
    (hn : ∀ w, n (neg w) = n w) (hz : ∀ w, z (neg w) = z w) (a b : α) :
    ENNReal.ofReal (n b ^ 2) * ∑' m, bsdf μ dir side K n z m (neg b) (neg a) =
      ENNReal.ofReal (n a ^ 2) * ∑' m, bsdf μ dir side K n z m a b := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => bsdf_reciprocal μ dir side neg K n z hμ hdir hside hK hn hz m a b

end MtlxSpec.LightBsdf.WalkSumRefract
