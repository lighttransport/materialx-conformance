import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MtlxSpec.Extension.LightBsdfWalkReverse

/-! EXT-SUPPORT: EXT-003 — reciprocity of the reflection walk, summed over every number of bounces.

A reflection path is its directions `a, x₁ … x_m, b` and the heights of its `m + 1` collisions. Its
density per projected cosine is the chain of attenuations of `LightBsdfWalkReverse`, times one kernel
value per collision, over the cosines of all its directions (the form `LightBsdfWalkPath` derives).
The kernel is any `K` with `K (-y) (-x) = K x y`, as the visible normal and Fresnel terms are.

`bsdf_reciprocal`: the integral over directions and heights, and `total_reciprocal`: its sum over all
bounce counts, are unchanged when the two ends are exchanged. The direction measure is any σ-finite
one that the flip `w ↦ -w` preserves.

Not here: refraction in the integral (the per-path statement is `path_reciprocal`), a cap on the number
of bounces beyond the termwise statement, and the sampler's densities. -/

namespace MtlxSpec.LightBsdf.WalkSum
open MeasureTheory Real WalkReverse
open scoped ENNReal

/-- SPEC: MaterialX.PBRSpec.md L375-389. Segments of a path: each direction with the height where its
segment ends, the last one at `h0`. -/
def segs {α : Type*} (dir : α → Dir) : List α → List ℝ → ℝ → List (Dir × ℝ)
  | w :: ws, h :: hs, h0 => (dir w, h) :: segs dir ws hs h0
  | [w], [], h0 => [(dir w, h0)]
  | _, _, _ => []

private theorem segs_snoc {α : Type*} (dir : α → Dir) (ws : List α) (hs : List ℝ) (w : α) (h g : ℝ)
    (hl : ws.length = hs.length + 1) :
    segs dir (ws ++ [w]) (hs ++ [h]) g = segs dir ws hs h ++ [(dir w, g)] := by
  induction hs generalizing ws with
  | nil =>
    match ws, hl with
    | [x], _ => simp [segs]
  | cons k hs ih =>
    match ws, hl with
    | x :: ws, hl =>
      simp only [List.cons_append, segs]
      rw [ih ws (by simpa using hl)]

private theorem reverse_segs {α : Type*} (dir : α → Dir) (neg : α → α)
    (hneg : ∀ w, dir (neg w) = (dir w).rev) (hs : List ℝ) (ws : List α) (a g : ℝ)
    (hl : ws.length = hs.length + 1) :
    reverse a (segs dir ws hs g) = segs dir (ws.reverse.map neg) hs.reverse a := by
  induction hs generalizing ws a with
  | nil =>
    match ws, hl with
    | [w], _ => simp [segs, reverse, hneg]
  | cons h hs ih =>
    match ws, hl with
    | w :: ws, hl =>
      have hl' : ws.length = hs.length + 1 := by simpa using hl
      simp only [segs, reverse]
      rw [ih ws h hl']
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [segs_snoc dir _ _ _ _ _ (by simpa using hl'), hneg]

/-- SPEC: MaterialX.PBRSpec.md L375-389. One kernel value per collision. -/
noncomputable def kernels {α : Type*} (K : α → α → ℝ) : List α → ℝ
  | x :: y :: l => K x y * kernels K (y :: l)
  | _ => 1

private theorem kernels_snoc {α : Type*} (K : α → α → ℝ) (l : List α) (x y : α) :
    kernels K (l ++ [x, y]) = kernels K (l ++ [x]) * K x y := by
  induction l with
  | nil => simp [kernels]
  | cons z l ih =>
    cases l with
    | nil => simp [kernels]
    | cons u l =>
      simp only [List.cons_append, kernels] at ih ⊢
      rw [ih, mul_assoc]

private theorem kernels_reverse {α : Type*} (K : α → α → ℝ) (neg : α → α)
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

/-- SPEC: MaterialX.PBRSpec.md L375-389. Density of one reflection path per projected cosine. -/
noncomputable def density {α : Type*} (dir : α → Dir) (K : α → α → ℝ) (z : α → ℝ) (ws : List α)
    (hs : List ℝ) : ℝ :=
  chain 0 (segs dir ws hs 0) * kernels K ws / (ws.map z).prod

private theorem last_segs {α : Type*} (dir : α → Dir) (hs : List ℝ) (ws : List α) (a g : ℝ)
    (hl : ws.length = hs.length + 1) : last a (segs dir ws hs g) = g := by
  induction hs generalizing ws a with
  | nil =>
    match ws, hl with
    | [w], _ => rfl
  | cons h hs ih =>
    match ws, hl with
    | w :: ws, hl => exact ih ws h (by simpa using hl)

/-- SPEC: MaterialX.PBRSpec.md L375-389. **One path**, directions and heights together, has the same
density read backwards. -/
theorem density_reverse {α : Type*} (dir : α → Dir) (neg : α → α) (K : α → α → ℝ) (z : α → ℝ)
    (hdir : ∀ w, dir (neg w) = (dir w).rev) (hK : ∀ x y, K (neg y) (neg x) = K x y)
    (hz : ∀ w, z (neg w) = z w) (ws : List α) (hs : List ℝ) (hl : ws.length = hs.length + 1) :
    density dir K z (ws.reverse.map neg) hs.reverse = density dir K z ws hs := by
  have h1 : segs dir (ws.reverse.map neg) hs.reverse 0 = reverse 0 (segs dir ws hs 0) :=
    (reverse_segs dir neg hdir hs ws 0 0 hl).symm
  have hz' : (ws.reverse.map neg).map z = (ws.map z).reverse := by
    simp [List.map_reverse, Function.comp_def, hz]
  unfold density
  rw [h1, reflect_reverse _ (last_segs dir hs ws 0 0 hl), kernels_reverse K neg hK, hz',
    List.prod_reverse]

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

/-- SPEC: MaterialX.PBRSpec.md L375-389. The part of the reflection BSDF with `m + 1` bounces. -/
noncomputable def bsdf {α : Type*} [MeasurableSpace α] (μ : Measure α) (dir : α → Dir)
    (K : α → α → ℝ) (z : α → ℝ) (m : ℕ) (a b : α) : ℝ≥0∞ :=
  ∫⁻ x : Fin m → α, (∫⁻ t : Fin (m + 1) → ℝ,
    ENNReal.ofReal (density dir K z (a :: (List.ofFn x ++ [b])) (List.ofFn t))) ∂Measure.pi fun _ => μ

private theorem piRev_apply {β : Type*} [MeasurableSpace β] {n : ℕ} (f : Fin n → β) (i : Fin n) :
    MeasurableEquiv.piCongrLeft (fun _ => β) Fin.revPerm f i = f i.rev := by
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => β) Fin.revPerm f i.rev
  simpa [Fin.revPerm_apply] using this

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Reciprocity at every bounce count.** -/
theorem bsdf_reciprocal {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (dir : α → Dir) (neg : α ≃ᵐ α) (K : α → α → ℝ) (z : α → ℝ) (hμ : MeasurePreserving neg μ μ)
    (hdir : ∀ w, dir (neg w) = (dir w).rev)
    (hK : ∀ x y, K (neg y) (neg x) = K x y) (hz : ∀ w, z (neg w) = z w) (m : ℕ) (a b : α) :
    bsdf μ dir K z m (neg b) (neg a) = bsdf μ dir K z m a b := by
  let ex : (Fin m → α) ≃ᵐ (Fin m → α) :=
    (MeasurableEquiv.piCongrRight fun _ => neg).trans
      (MeasurableEquiv.piCongrLeft (fun _ => α) Fin.revPerm)
  let et : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) Fin.revPerm
  have hex : MeasurePreserving ex (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin m => μ) Fin.revPerm).comp
      (measurePreserving_pi (fun _ => μ) (fun _ => μ) fun _ => hμ)
  have het : MeasurePreserving et volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) Fin.revPerm
  unfold bsdf
  rw [← hex.lintegral_comp_emb ex.measurableEmbedding]
  refine lintegral_congr fun x => ?_
  rw [← het.lintegral_comp_emb et.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  have hx : ex x = fun i => neg (x i.rev) := by
    funext i
    exact piRev_apply (fun j => neg (x j)) i
  have ht : et t = fun i => t i.rev := by
    funext i
    exact piRev_apply t i
  have hl : (neg b :: (List.ofFn (ex x) ++ [neg a])) =
      (a :: (List.ofFn x ++ [b])).reverse.map neg := by
    rw [hx, ofFn_rev fun i => neg (x i)]
    have : (List.ofFn fun i => neg (x i)) = (List.ofFn x).map neg := by
      rw [List.map_ofFn]; rfl
    simp [this]
  rw [hl, ht, ofFn_rev t, density_reverse dir neg K z hdir hK hz _ _ (by simp)]

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The reflection walk is reciprocal**, summed over every
number of bounces. -/
theorem total_reciprocal {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (dir : α → Dir) (neg : α ≃ᵐ α) (K : α → α → ℝ) (z : α → ℝ) (hμ : MeasurePreserving neg μ μ)
    (hdir : ∀ w, dir (neg w) = (dir w).rev)
    (hK : ∀ x y, K (neg y) (neg x) = K x y) (hz : ∀ w, z (neg w) = z w) (a b : α) :
    ∑' m, bsdf μ dir K z m (neg b) (neg a) = ∑' m, bsdf μ dir K z m a b :=
  tsum_congr fun m => bsdf_reciprocal μ dir neg K z hμ hdir hK hz m a b

end MtlxSpec.LightBsdf.WalkSum
