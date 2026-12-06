import HairSpec.LutNodeCertCommon

/-! Certified LUT nodes 0 of the fitted exp(-x) table. -/

namespace HairSpec

theorem lut_node_000 :
    |(1.0 : ℝ) - Real.exp (-(0 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (0 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(1.0 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (1.0 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(0 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_001 :
    |(0.9844964370054085 : ℝ) - Real.exp (-(1 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (1 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9844964370054085 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9844964370054085 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(1 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_002 :
    |(0.9692332344763441 : ℝ) - Real.exp (-(2 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (2 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9692332344763441 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9692332344763441 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(2 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_003 :
    |(0.9542066659691884 : ℝ) - Real.exp (-(3 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (3 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9542066659691884 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9542066659691884 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(3 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_004 :
    |(0.9394130628134758 : ℝ) - Real.exp (-(4 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (4 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9394130628134758 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9394130628134758 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(4 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_005 :
    |(0.9248488132162048 : ℝ) - Real.exp (-(5 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (5 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9248488132162048 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9248488132162048 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(5 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_006 :
    |(0.9105103613800342 : ℝ) - Real.exp (-(6 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (6 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.9105103613800342 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.9105103613800342 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(6 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_007 :
    |(0.8963942066351505 : ℝ) - Real.exp (-(7 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (7 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8963942066351505 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8963942066351505 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(7 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_008 :
    |(0.8824969025845955 : ℝ) - Real.exp (-(8 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (8 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8824969025845955 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8824969025845955 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(8 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_009 :
    |(0.8688150562628432 : ℝ) - Real.exp (-(9 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (9 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8688150562628432 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8688150562628432 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(9 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_010 :
    |(0.8553453273074225 : ℝ) - Real.exp (-(10 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (10 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8553453273074225 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8553453273074225 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(10 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_011 :
    |(0.8420844271433824 : ℝ) - Real.exp (-(11 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (11 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8420844271433824 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8420844271433824 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(11 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_012 :
    |(0.8290291181804004 : ℝ) - Real.exp (-(12 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (12 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8290291181804004 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8290291181804004 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(12 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_013 :
    |(0.8161762130223398 : ℝ) - Real.exp (-(13 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (13 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8161762130223398 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8161762130223398 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(13 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_014 :
    |(0.8035225736890608 : ℝ) - Real.exp (-(14 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (14 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.8035225736890608 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.8035225736890608 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(14 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_015 :
    |(0.791065110850296 : ℝ) - Real.exp (-(15 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (15 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.791065110850296 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.791065110850296 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(15 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_016 :
    |(0.7788007830714049 : ℝ) - Real.exp (-(16 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (16 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7788007830714049 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7788007830714049 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(16 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_017 :
    |(0.76672659607082 : ℝ) - Real.exp (-(17 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (17 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.76672659607082 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.76672659607082 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(17 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_018 :
    |(0.7548396019890073 : ℝ) - Real.exp (-(18 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (18 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7548396019890073 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7548396019890073 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(18 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_019 :
    |(0.7431368986687583 : ℝ) - Real.exp (-(19 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (19 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7431368986687583 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7431368986687583 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(19 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_020 :
    |(0.7316156289466418 : ℝ) - Real.exp (-(20 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (20 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7316156289466418 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7316156289466418 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(20 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_021 :
    |(0.7202729799554398 : ℝ) - Real.exp (-(21 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (21 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7202729799554398 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7202729799554398 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(21 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_022 :
    |(0.7091061824373984 : ℝ) - Real.exp (-(22 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (22 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.7091061824373984 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.7091061824373984 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(22 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_023 :
    |(0.6981125100681258 : ℝ) - Real.exp (-(23 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (23 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6981125100681258 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6981125100681258 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(23 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_024 :
    |(0.6872892787909722 : ℝ) - Real.exp (-(24 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (24 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6872892787909722 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6872892787909722 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(24 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_025 :
    |(0.676633846161729 : ℝ) - Real.exp (-(25 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (25 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.676633846161729 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.676633846161729 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(25 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_026 :
    |(0.6661436107034878 : ℝ) - Real.exp (-(26 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (26 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6661436107034878 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6661436107034878 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(26 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_027 :
    |(0.6558160112715016 : ℝ) - Real.exp (-(27 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (27 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6558160112715016 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6558160112715016 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(27 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_028 :
    |(0.645648526427892 : ℝ) - Real.exp (-(28 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (28 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.645648526427892 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.645648526427892 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(28 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_029 :
    |(0.635638673826052 : ℝ) - Real.exp (-(29 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (29 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.635638673826052 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.635638673826052 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(29 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_030 :
    |(0.6257840096045911 : ℝ) - Real.exp (-(30 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (30 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6257840096045911 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6257840096045911 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(30 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_031 :
    |(0.6160821277906783 : ℝ) - Real.exp (-(31 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (31 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6160821277906783 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6160821277906783 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(31 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_032 :
    |(0.6065306597126334 : ℝ) - Real.exp (-(32 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (32 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.6065306597126334 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.6065306597126334 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(32 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_033 :
    |(0.5971272734216274 : ℝ) - Real.exp (-(33 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (33 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5971272734216274 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5971272734216274 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(33 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_034 :
    |(0.5878696731223465 : ℝ) - Real.exp (-(34 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (34 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5878696731223465 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5878696731223465 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(34 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_035 :
    |(0.5787555986124843 : ℝ) - Real.exp (-(35 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (35 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5787555986124843 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5787555986124843 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(35 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_036 :
    |(0.569782824730923 : ℝ) - Real.exp (-(36 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (36 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.569782824730923 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.569782824730923 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(36 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_037 :
    |(0.5609491608144708 : ℝ) - Real.exp (-(37 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (37 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5609491608144708 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5609491608144708 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(37 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_038 :
    |(0.5522524501630204 : ℝ) - Real.exp (-(38 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (38 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5522524501630204 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5522524501630204 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(38 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_039 :
    |(0.5436905695130004 : ℝ) - Real.exp (-(39 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (39 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5436905695130004 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5436905695130004 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(39 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_040 :
    |(0.5352614285189903 : ℝ) - Real.exp (-(40 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (40 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5352614285189903 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5352614285189903 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(40 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_041 :
    |(0.5269629692433709 : ℝ) - Real.exp (-(41 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (41 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5269629692433709 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5269629692433709 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(41 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_042 :
    |(0.5187931656538893 : ℝ) - Real.exp (-(42 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (42 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5187931656538893 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5187931656538893 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(42 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_043 :
    |(0.5107500231290107 : ℝ) - Real.exp (-(43 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (43 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5107500231290107 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5107500231290107 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(43 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_044 :
    |(0.5028315779709409 : ℝ) - Real.exp (-(44 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (44 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.5028315779709409 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.5028315779709409 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(44 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_045 :
    |(0.4950358969261986 : ℝ) - Real.exp (-(45 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (45 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4950358969261986 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4950358969261986 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(45 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_046 :
    |(0.4873610767136191 : ℝ) - Real.exp (-(46 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (46 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4873610767136191 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4873610767136191 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(46 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_047 :
    |(0.4798052435596775 : ℝ) - Real.exp (-(47 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (47 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4798052435596775 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4798052435596775 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(47 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_048 :
    |(0.4723665527410147 : ℝ) - Real.exp (-(48 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (48 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4723665527410147 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4723665527410147 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(48 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_049 :
    |(0.4650431881340563 : ℝ) - Real.exp (-(49 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (49 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4650431881340563 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4650431881340563 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(49 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_050 :
    |(0.45783336177161427 : ℝ) - Real.exp (-(50 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (50 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.45783336177161427 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.45783336177161427 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(50 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_051 :
    |(0.4507353134063624 : ℝ) - Real.exp (-(51 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (51 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4507353134063624 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4507353134063624 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(51 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_052 :
    |(0.44374731008107987 : ℝ) - Real.exp (-(52 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (52 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.44374731008107987 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.44374731008107987 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(52 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_053 :
    |(0.4368676457055573 : ℝ) - Real.exp (-(53 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (53 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4368676457055573 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4368676457055573 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(53 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_054 :
    |(0.43009464064006225 : ℝ) - Real.exp (-(54 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (54 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.43009464064006225 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.43009464064006225 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(54 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_055 :
    |(0.4234266412852628 : ℝ) - Real.exp (-(55 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (55 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4234266412852628 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4234266412852628 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(55 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_056 :
    |(0.4168620196785084 : ℝ) - Real.exp (-(56 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (56 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4168620196785084 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4168620196785084 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(56 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_057 :
    |(0.41039917309637 : ℝ) - Real.exp (-(57 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (57 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.41039917309637 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.41039917309637 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(57 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_058 :
    |(0.4040365236633421 : ℝ) - Real.exp (-(58 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (58 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.4040365236633421 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.4040365236633421 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(58 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_059 :
    |(0.39777251796661167 : ℝ) - Real.exp (-(59 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (59 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.39777251796661167 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.39777251796661167 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(59 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_060 :
    |(0.391605626676799 : ℝ) - Real.exp (-(60 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (60 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.391605626676799 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.391605626676799 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(60 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_061 :
    |(0.3855343441745787 : ℝ) - Real.exp (-(61 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (61 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3855343441745787 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3855343441745787 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(61 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_062 :
    |(0.3795571881830896 : ℝ) - Real.exp (-(62 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (62 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3795571881830896 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3795571881830896 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(62 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_063 :
    |(0.373672699406043 : ℝ) - Real.exp (-(63 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (63 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.373672699406043 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.373672699406043 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(63 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_064 :
    |(0.36787944117144233 : ℝ) - Real.exp (-(64 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (64 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.36787944117144233 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.36787944117144233 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(64 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_065 :
    |(0.3621759990808257 : ℝ) - Real.exp (-(65 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (65 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3621759990808257 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3621759990808257 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(65 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_066 :
    |(0.356560980663947 : ℝ) - Real.exp (-(66 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (66 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.356560980663947 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.356560980663947 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(66 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_067 :
    |(0.3510330150388101 : ℝ) - Real.exp (-(67 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (67 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3510330150388101 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3510330150388101 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(67 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_068 :
    |(0.3455907525769745 : ℝ) - Real.exp (-(68 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (68 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3455907525769745 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3455907525769745 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(68 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_069 :
    |(0.34023286457404905 : ℝ) - Real.exp (-(69 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (69 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.34023286457404905 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.34023286457404905 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(69 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_070 :
    |(0.33495804292529496 : ℝ) - Real.exp (-(70 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (70 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.33495804292529496 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.33495804292529496 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(70 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_071 :
    |(0.3297649998062575 : ℝ) - Real.exp (-(71 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (71 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3297649998062575 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3297649998062575 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(71 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_072 :
    |(0.32465246735834974 : ℝ) - Real.exp (-(72 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (72 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.32465246735834974 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.32465246735834974 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(72 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_073 :
    |(0.31961919737930994 : ℝ) - Real.exp (-(73 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (73 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.31961919737930994 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.31961919737930994 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(73 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_074 :
    |(0.314663961018459 : ℝ) - Real.exp (-(74 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (74 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.314663961018459 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.314663961018459 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(74 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_075 :
    |(0.30978554847668166 : ℝ) - Real.exp (-(75 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (75 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.30978554847668166 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.30978554847668166 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(75 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_076 :
    |(0.3049827687110593 : ℝ) - Real.exp (-(76 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (76 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.3049827687110593 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.3049827687110593 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(76 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_077 :
    |(0.30025444914408245 : ℝ) - Real.exp (-(77 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (77 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.30025444914408245 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.30025444914408245 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(77 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_078 :
    |(0.29559943537737077 : ℝ) - Real.exp (-(78 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (78 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.29559943537737077 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.29559943537737077 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(78 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_079 :
    |(0.29101659090983195 : ℝ) - Real.exp (-(79 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (79 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.29101659090983195 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.29101659090983195 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(79 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_080 :
    |(0.2865047968601901 : ℝ) - Real.exp (-(80 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (80 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.2865047968601901 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.2865047968601901 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(80 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_081 :
    |(0.28206295169381546 : ℝ) - Real.exp (-(81 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (81 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.28206295169381546 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.28206295169381546 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(81 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_082 :
    |(0.27768997095378994 : ℝ) - Real.exp (-(82 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (82 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.27768997095378994 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.27768997095378994 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(82 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_083 :
    |(0.27338478699614155 : ℝ) - Real.exp (-(83 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (83 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.27338478699614155 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.27338478699614155 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(83 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_084 :
    |(0.26914634872918386 : ℝ) - Real.exp (-(84 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (84 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.26914634872918386 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.26914634872918386 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(84 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_085 :
    |(0.26497362135689667 : ℝ) - Real.exp (-(85 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (85 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.26497362135689667 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.26497362135689667 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(85 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

end HairSpec
