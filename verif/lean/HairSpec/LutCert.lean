import HairSpec.LutCertData
import HairSpec.FastRigor

/-!
# Certified `exp(-x)` LUT nodes

All 513 committed nodes of `materialx/hair/1.0/hair_fast_table.json` are within
`10⁻¹⁰` of `exp(-k/64)`. One Taylor enclosure of `q = exp(-1/64)` is propagated
by fixed-point products `q^k` (floor below, `+1` above); `lutCheck` compares every
node against that interval in `ℕ` and the kernel evaluates it with GMP arithmetic
(`decide`, no `native_decide`). Replaces the former 513 per-node `norm_num` proofs.
-/

namespace HairSpec

open Real

/-- Value of a stored node `(m, e)`. -/
noncomputable def lutVal (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / 10 ^ p.2

/-- One node lies within `10⁻¹⁰` of every point of `[lo/B, hi/B]`. -/
def lutNodeOk (p : ℕ × ℕ) (lo hi : ℕ) : Bool :=
  Nat.ble (p.1 * lutB * 10 ^ 10) (lo * 10 ^ (p.2 + 10) + lutB * 10 ^ p.2) &&
  Nat.ble (hi * 10 ^ (p.2 + 10)) (p.1 * lutB * 10 ^ 10 + lutB * 10 ^ p.2)

/-- Walk the table, multiplying the enclosure by `[lutQLo, lutQHi] / lutB` per node. -/
def lutCheck : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: t, lo, hi =>
    lutNodeOk p lo hi && lutCheck t (lo * lutQLo / lutB) (hi * lutQHi / lutB + 1)

theorem lutCheck_data : lutCheck lutNodeData lutB lutB = true := by decide +kernel

lemma lutB_pos : (0 : ℝ) < lutB := by unfold lutB; positivity

lemma lutQ_enclosure :
    (lutQLo : ℝ) / lutB ≤ exp (-(1 / 64)) ∧ exp (-(1 / 64)) ≤ (lutQHi : ℝ) / lutB := by
  have hb := Real.exp_bound (x := -(1 / 64 : ℝ)) (by norm_num) (n := 10) (by norm_num)
  rw [abs_le] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num [lutQLo, lutQHi, lutB] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

lemma lutNodeOk_sound {p : ℕ × ℕ} {lo hi : ℕ} {x : ℝ} (h : lutNodeOk p lo hi = true)
    (hlo : (lo : ℝ) / lutB ≤ x) (hhi : x ≤ (hi : ℝ) / lutB) :
    |lutVal p - x| ≤ 1 / 10 ^ 10 := by
  simp only [lutNodeOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have r1 : ((p.1 * lutB * 10 ^ 10 : ℕ) : ℝ) ≤ ((lo * 10 ^ (p.2 + 10) + lutB * 10 ^ p.2 : ℕ) : ℝ) :=
    by exact_mod_cast h1
  have r2 : ((hi * 10 ^ (p.2 + 10) : ℕ) : ℝ) ≤ ((p.1 * lutB * 10 ^ 10 + lutB * 10 ^ p.2 : ℕ) : ℝ) :=
    by exact_mod_cast h2
  push_cast at r1 r2
  rw [pow_add] at r1 r2
  have hB := lutB_pos
  have he : (0 : ℝ) < 10 ^ p.2 := by positivity
  have ht : (0 : ℝ) < 10 ^ 10 := by positivity
  have hlo' : (lo : ℝ) ≤ x * lutB := (div_le_iff₀ hB).1 hlo
  have hhi' : x * lutB ≤ hi := (le_div_iff₀ hB).1 hhi
  have hD : (0 : ℝ) < lutB * 10 ^ p.2 * 10 ^ 10 := by positivity
  have key : lutVal p - x =
      ((p.1 : ℝ) * lutB * 10 ^ 10 - x * lutB * 10 ^ p.2 * 10 ^ 10) /
        (lutB * 10 ^ p.2 * 10 ^ 10) := by
    unfold lutVal; field_simp
  have hone : (1 : ℝ) / 10 ^ 10 = (lutB * 10 ^ p.2) / (lutB * 10 ^ p.2 * 10 ^ 10) := by
    field_simp
  rw [key, hone, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [abs_le]
  have a1 := mul_le_mul_of_nonneg_right hlo' (le_of_lt (mul_pos he ht))
  have a2 := mul_le_mul_of_nonneg_right hhi' (le_of_lt (mul_pos he ht))
  constructor <;> nlinarith

lemma lut_step_lo {lo : ℕ} {y : ℝ} (hy : (lo : ℝ) / lutB ≤ y) :
    ((lo * lutQLo / lutB : ℕ) : ℝ) / lutB ≤ y * exp (-(1 / 64)) := by
  have hB := lutB_pos
  have hc : ((lo * lutQLo / lutB : ℕ) : ℝ) ≤ ((lo * lutQLo : ℕ) : ℝ) / lutB := Nat.cast_div_le
  have hq := lutQ_enclosure.1
  have hq0 : (0 : ℝ) ≤ (lutQLo : ℝ) / lutB := by positivity
  calc ((lo * lutQLo / lutB : ℕ) : ℝ) / lutB ≤ ((lo * lutQLo : ℕ) : ℝ) / lutB / lutB :=
        div_le_div_of_nonneg_right hc hB.le
    _ = ((lo : ℝ) / lutB) * ((lutQLo : ℝ) / lutB) := by push_cast; ring
    _ ≤ y * exp (-(1 / 64)) := mul_le_mul hy hq hq0 (le_trans (by positivity) hy)

lemma lut_step_hi {hi : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ (hi : ℝ) / lutB) :
    y * exp (-(1 / 64)) ≤ ((hi * lutQHi / lutB + 1 : ℕ) : ℝ) / lutB := by
  have hB := lutB_pos
  have hBn : 0 < lutB := by unfold lutB; positivity
  have hlt := Nat.lt_div_mul_add (a := hi * lutQHi) hBn
  have hc : ((hi * lutQHi : ℕ) : ℝ) ≤ ((hi * lutQHi / lutB + 1 : ℕ) : ℝ) * lutB := by
    have : hi * lutQHi ≤ (hi * lutQHi / lutB + 1) * lutB := by rw [add_mul, one_mul]; omega
    exact_mod_cast this
  have hq := lutQ_enclosure.2
  calc y * exp (-(1 / 64)) ≤ ((hi : ℝ) / lutB) * ((lutQHi : ℝ) / lutB) :=
        mul_le_mul hy hq (exp_pos _).le (le_trans hy0 hy)
    _ = ((hi * lutQHi : ℕ) : ℝ) / lutB / lutB := by push_cast; ring
    _ ≤ ((hi * lutQHi / lutB + 1 : ℕ) : ℝ) / lutB :=
        div_le_div_of_nonneg_right ((div_le_iff₀ hB).2 hc) hB.le

theorem lutCheck_sound : ∀ (l : List (ℕ × ℕ)) (k lo hi : ℕ), lutCheck l lo hi = true →
    (lo : ℝ) / lutB ≤ exp (-(1 / 64)) ^ k → exp (-(1 / 64)) ^ k ≤ (hi : ℝ) / lutB →
    ∀ j (hj : j < l.length), |lutVal l[j] - exp (-(1 / 64)) ^ (k + j)| ≤ 1 / 10 ^ 10
  | [], _, _, _, _, _, _, j, hj => absurd hj (by simp)
  | p :: t, k, lo, hi, h, hlo, hhi, j, hj => by
    simp only [lutCheck, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using lutNodeOk_sound h.1 hlo hhi
    | succ j =>
      have ih := lutCheck_sound t (k + 1) _ _ h.2
        (by rw [pow_succ]; exact lut_step_lo hlo)
        (by rw [pow_succ]; exact lut_step_hi (by positivity) hhi) j
        (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

lemma lutNodeData_length : lutNodeData.length = 513 := by decide +kernel

/-- Stored LUT node `k` (`0` outside the table). -/
noncomputable def lutNode (k : ℕ) : ℝ := lutVal (lutNodeData.getD k (0, 0))

/-- **Every committed LUT node is within `10⁻¹⁰` of `exp(-k/64)`.** -/
theorem lut_node_cert {k : ℕ} (hk : k ≤ 512) :
    |lutNode k - exp (-(k : ℝ) / 64)| ≤ 1 / 10 ^ 10 := by
  have hk' : k < lutNodeData.length := by rw [lutNodeData_length]; omega
  have h := lutCheck_sound lutNodeData 0 lutB lutB lutCheck_data
    (by simp [div_self lutB_pos.ne']) (by simp [div_self lutB_pos.ne']) k hk'
  have hx : exp (-(k : ℝ) / 64) = exp (-(1 / 64)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hx]
  have hg : lutNodeData.getD k (0, 0) = lutNodeData[k] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  unfold lutNode
  rw [hg]
  simpa using h

/-- The 512-cell LUT built from the **stored** nodes (what `fast_exp_neg` reads). -/
noncomputable def expLutStored (x : ℝ) : ℝ :=
  let k : ℕ := min (Nat.floor (x * 64)) 511
  linearInterp ((k : ℝ) / 64) ((k : ℝ) / 64 + 1 / 64) (lutNode k) (lutNode (k + 1)) x

/-- **Stored-table LUT error on `[0, 8]`: `≤ 1/128 + 10⁻¹⁰`, proved end to end.** -/
theorem expLutStored_error_le {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) :
    |expLutStored x - exp (-x)| ≤ 1 / 10 ^ 10 + 1 / 128 := by
  have hmem := expLut512_cell_mem hx0 hx8
  set k : ℕ := min (Nat.floor (x * 64)) 511 with hkdef
  have hk : k ≤ 511 := min_le_right _ _
  have ha : 0 ≤ (k : ℝ) / 64 := by positivity
  have hfa := lut_node_cert (k := k) (by omega)
  have hfb := lut_node_cert (k := k + 1) (by omega)
  have hb : exp (-((k + 1 : ℕ) : ℝ) / 64) = exp (-((k : ℝ) / 64 + 1 / 64)) := by
    congr 1; push_cast; ring
  have ha' : exp (-(k : ℝ) / 64) = exp (-((k : ℝ) / 64)) := by congr 1; ring
  rw [hb] at hfb
  rw [ha'] at hfa
  exact exp_lut_512_cell_error_of_nodes ha hmem hfa hfb

lemma exp_neg_le_eight_ge {t : ℝ} (ht : t ≤ 8) : (1 : ℝ) / 6561 ≤ exp (-t) := by
  have h3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h8 : exp 8 ≤ 6561 := by
    calc exp 8 = exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 8
      _ = 6561 := by norm_num
  have hmono : exp (-8) ≤ exp (-t) := Real.exp_le_exp.2 (by linarith)
  have : (1 : ℝ) / 6561 ≤ exp (-8) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 8) h8
  linarith

/-- Every stored node is positive. -/
theorem lutNode_pos {k : ℕ} (hk : k ≤ 512) : 0 < lutNode k := by
  have h := lut_node_cert hk
  have hk8 : (k : ℝ) / 64 ≤ 8 := by
    have : (k : ℝ) ≤ 512 := by exact_mod_cast hk
    linarith
  have he := exp_neg_le_eight_ge hk8
  rw [abs_le] at h
  have : exp (-(k : ℝ) / 64) = exp (-((k : ℝ) / 64)) := by ring_nf
  rw [this] at h
  linarith [h.1]

theorem expLutStored_pos {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) : 0 < expLutStored x := by
  have hmem := expLut512_cell_mem hx0 hx8
  unfold expLutStored
  have hk : min (Nat.floor (x * 64)) 511 ≤ 511 := min_le_right _ _
  exact linearInterp_pos (by linarith) hmem (lutNode_pos (by omega)) (lutNode_pos (by omega))

/-- **Logistic error with the stored table:** `(1/128 + 10⁻¹⁰) / s` on the table domain. -/
theorem hairLogistic_expLutStored_error {x s : ℝ} (hs : 0 < s)
    (hx0 : 0 ≤ x / s) (hx8 : x / s ≤ 8) :
    |expLutStored (x / s) / (s * (1 + expLutStored (x / s)) ^ 2) - hairLogistic x s| ≤
      (1 / 10 ^ 10 + 1 / 128) / s :=
  hairLogistic_perturb hs (expLutStored_pos hx0 hx8).le
    (by simpa [neg_div] using expLutStored_error_le hx0 hx8)

end HairSpec
