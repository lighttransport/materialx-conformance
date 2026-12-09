import MtlxSpec.AlbedoIsotropicWitness

/-!
# Straight-line programs shared with the Rocq leaf checker

`ROp` and `rrun` are the Lean copy of `verif/rocq/MtlxAlbedo/Prog.v` (`op`, `rrun`): node `k` of a
program refers to earlier nodes by index, and results are stored newest first. `matchExpr` checks,
by evaluation, that node `k` of a program computes the same real function as a Lean `Expr`;
`matchExpr_sound` proves it. Both sides print the same op lists (`AlbedoRocqPrograms.lean`,
`MtlxAlbedo/Programs.v`, written by `Gen/AlbedoRocqExport.lean`).
-/

namespace MtlxSpec.Certified
open MtlxSpec.Binary32
set_option autoImplicit false

inductive ROp where
  | var (n : Nat) | lit (n : Int) (d : Nat) | neg (a : Nat) | add (a b : Nat) | sub (a b : Nat)
  | mul (a b : Nat) | sq (a : Nat) | inv (a : Nat) | div (a b : Nat) | sqrt (a : Nat)
  | nonneg (a : Nat) | sel (c a b : Nat)
  deriving Repr, DecidableEq

/-- Node `n` of a result list stored newest first (Rocq `rget`). -/
noncomputable def rget (r : List ℝ) (n : Nat) : ℝ := r.getD (r.length - 1 - n) 0

noncomputable def ROp.value (env : Nat → ℝ) (g : Nat → ℝ) : ROp → ℝ
  | .var n => env n
  | .lit n d => (n:ℝ) / (d:ℝ)
  | .neg a => -g a
  | .add a b => g a + g b
  | .sub a b => g a - g b
  | .mul a b => g a * g b
  | .sq a => g a * g a
  | .inv a => (g a)⁻¹
  | .div a b => g a / g b
  | .sqrt a => Real.sqrt (g a)
  | .nonneg a => max 0 (g a)
  | .sel c a b => if g c ≤ 0 then g a else g b

noncomputable def rstep (env : Nat → ℝ) (r : List ℝ) (o : ROp) : List ℝ := o.value env (rget r) :: r

noncomputable def rrun (p : List ROp) (env : Nat → ℝ) : List ℝ := p.foldl (rstep env) []

theorem rrun_append (p q : List ROp) (env : Nat → ℝ) :
    rrun (p ++ q) env = q.foldl (rstep env) (rrun p env) := by
  simp only [rrun, List.foldl_append]

theorem foldl_rstep_length (q : List ROp) (env : Nat → ℝ) (r : List ℝ) :
    (q.foldl (rstep env) r).length = r.length + q.length := by
  induction q generalizing r with
  | nil => simp
  | cons o q ih => simp only [List.foldl_cons, ih, rstep, List.length_cons]; omega

theorem rget_cons (x : ℝ) (r : List ℝ) (n : Nat) (h : n < r.length) : rget (x :: r) n = rget r n := by
  unfold rget
  have : (x :: r).length - 1 - n = (r.length - 1 - n) + 1 := by simp; omega
  rw [this]; rfl

theorem rget_foldl (q : List ROp) (env : Nat → ℝ) (r : List ℝ) (n : Nat) (h : n < r.length) :
    rget (q.foldl (rstep env) r) n = rget r n := by
  induction q generalizing r with
  | nil => rfl
  | cons o q ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp [rstep]; omega)]
    exact rget_cons _ _ _ h

theorem rrun_length (p : List ROp) (env : Nat → ℝ) : (rrun p env).length = p.length := by
  simpa [rrun] using foldl_rstep_length p env []

/-- The value of node `k` depends only on the values of the earlier nodes. -/
theorem rget_rrun (p : List ROp) (env : Nat → ℝ) (k : Nat) (o : ROp) (hk : p[k]? = some o) :
    rget (rrun p env) k = o.value env (fun j => if j < k then rget (rrun p env) j else rget (rrun (p.take k) env) j) := by
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsplit : p = p.take k ++ [o] ++ p.drop (k+1) := by
    have ho : p[k] = o := (List.getElem?_eq_some_iff.mp hk).2
    calc p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hlt, ho]; simp
  have hlenk : (rrun (p.take k) env).length = k := by rw [rrun_length]; simp; omega
  have hmid : rrun (p.take k ++ [o]) env = o.value env (rget (rrun (p.take k) env)) :: rrun (p.take k) env := by
    rw [rrun_append]; rfl
  conv_lhs => rw [hsplit, rrun_append, hmid]
  rw [rget_foldl _ _ _ _ (by simp [hlenk])]
  have hk' : rget (o.value env (rget (rrun (p.take k) env)) :: rrun (p.take k) env) k =
      o.value env (rget (rrun (p.take k) env)) := by
    unfold rget; simp [hlenk]
  rw [hk']
  congr 1
  funext j
  split_ifs with hj
  · conv_rhs => rw [hsplit, rrun_append, hmid]
    rw [rget_foldl _ _ _ _ (by simp [hlenk]; omega), rget_cons _ _ _ (by rw [hlenk]; exact hj)]
  · rfl

/-- Node `k` of `p` computes `e`. Children must be earlier nodes. -/
def matchExpr (p : List ROp) : Nat → Expr → Bool
  | k, .var m => p[k]? == some (.var m)
  | k, .lit x => match p[k]? with
    | some (.lit n d) => decide (d ≠ 0 ∧ value x = (n:Rat) / (d:Rat))
    | _ => false
  | k, .neg x => match p[k]? with
    | some (.neg a) => decide (a < k) && matchExpr p a x
    | _ => false
  | k, .add x y => match p[k]? with
    | some (.add a b) => decide (a < k ∧ b < k) && matchExpr p a x && matchExpr p b y
    | _ => false
  | k, .sub x y => match p[k]? with
    | some (.sub a b) => decide (a < k ∧ b < k) && matchExpr p a x && matchExpr p b y
    | _ => false
  | k, .mul x y => match p[k]? with
    | some (.mul a b) => decide (a < k ∧ b < k) && matchExpr p a x && matchExpr p b y
    | some (.sq a) => decide (a < k) && matchExpr p a x && matchExpr p a y
    | _ => false
  | k, .inv x => match p[k]? with
    | some (.inv a) => decide (a < k) && matchExpr p a x
    | _ => false
  | k, .divide x y => match p[k]? with
    | some (.div a b) => decide (a < k ∧ b < k) && matchExpr p a x && matchExpr p b y
    | _ => false
  | k, .sqrt x => match p[k]? with
    | some (.sqrt a) => decide (a < k) && matchExpr p a x
    | _ => false
  | k, .ifLE0 x y z => match p[k]? with
    | some (.sel c a b) => decide (c < k ∧ a < k ∧ b < k) && matchExpr p c x && matchExpr p a y &&
        matchExpr p b z
    | some (.nonneg a) => decide (a < k ∧ y = exprZero) && matchExpr p a x && matchExpr p a z
    | _ => false

theorem matchExpr_sound (p : List ROp) (env : Nat → ℝ) (e : Expr) :
    ∀ k, matchExpr p k e = true → rget (rrun p env) k = e.real env := by
  induction e with
  | var m =>
    intro k h
    have hk : p[k]? = some (.var m) := by simpa [matchExpr] using h
    rw [rget_rrun p env k _ hk]; rfl
  | lit x =>
    intro k h
    unfold matchExpr at h
    split at h <;> try simp at h
    rename_i n d hk
    rw [rget_rrun p env k _ hk]
    simp only [ROp.value, Expr.real, h.2]
    push_cast; rfl
  | neg x ih =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hx⟩ := h
    rw [rget_rrun p env k _ hk]; simp only [ROp.value, Expr.real, ha, ↓reduceIte, ih a hx]
  | add x y ihx ihy =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a b hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩ := h
    rw [rget_rrun p env k _ hk]
    simp only [ROp.value, Expr.real, ha, hb, ↓reduceIte, ihx a hx, ihy b hy]
  | sub x y ihx ihy =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a b hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩ := h
    rw [rget_rrun p env k _ hk]
    simp only [ROp.value, Expr.real, ha, hb, ↓reduceIte, ihx a hx, ihy b hy]
  | mul x y ihx ihy =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    · rename_i a b hk
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩ := h
      rw [rget_rrun p env k _ hk]
      simp only [ROp.value, Expr.real, ha, hb, ↓reduceIte, ihx a hx, ihy b hy]
    · rename_i a hk
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ha, hx⟩, hy⟩ := h
      rw [rget_rrun p env k _ hk]
      simp only [ROp.value, Expr.real, ha, ↓reduceIte]
      rw [← ihx a hx, ← ihy a hy]
  | inv x ih =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hx⟩ := h
    rw [rget_rrun p env k _ hk]; simp only [ROp.value, Expr.real, ha, ↓reduceIte, ih a hx, one_div]
  | divide x y ihx ihy =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a b hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩ := h
    rw [rget_rrun p env k _ hk]
    simp only [ROp.value, Expr.real, ha, hb, ↓reduceIte, ihx a hx, ihy b hy]
  | sqrt x ih =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    rename_i a hk
    try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hx⟩ := h
    rw [rget_rrun p env k _ hk]; simp only [ROp.value, Expr.real, ha, ↓reduceIte, ih a hx]
  | ifLE0 x y z ihx ihy ihz =>
    intro k h; unfold matchExpr at h; split at h <;> try simp at h
    · rename_i c a b hk
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hc, ha, hb⟩, hx⟩, hy⟩, hz⟩ := h
      rw [rget_rrun p env k _ hk]
      simp only [ROp.value, Expr.real, hc, ha, hb, ↓reduceIte, ihx c hx, ihy a hy, ihz b hz]
    · rename_i a hk
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha, hy⟩, hx⟩, hz⟩ := h
      subst hy
      rw [rget_rrun p env k _ hk]
      simp only [ROp.value, Expr.real, ha, ↓reduceIte]
      rw [← ihz a hz, ihx a hx, exprZero_real]
      split_ifs with hc
      · exact max_eq_left hc
      · exact max_eq_right (le_of_not_ge hc)

end MtlxSpec.Certified
