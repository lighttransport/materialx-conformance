import HairSpec.LutNodeCertCommon

/-! Certified LUT nodes 5 of the fitted exp(-x) table. -/

namespace HairSpec

theorem lut_node_430 :
    |(0.0012080473297263435 : ℝ) - Real.exp (-(430 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (430 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0012080473297263435 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0012080473297263435 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(430 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_431 :
    |(0.001189318291849483 : ℝ) - Real.exp (-(431 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (431 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001189318291849483 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001189318291849483 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(431 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_432 :
    |(0.0011708796207911744 : ℝ) - Real.exp (-(432 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (432 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0011708796207911744 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0011708796207911744 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(432 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_433 :
    |(0.001152726814831155 : ℝ) - Real.exp (-(433 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (433 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001152726814831155 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001152726814831155 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(433 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_434 :
    |(0.0011348554420418653 : ℝ) - Real.exp (-(434 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (434 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0011348554420418653 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0011348554420418653 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(434 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_435 :
    |(0.001117261139206414 : ℝ) - Real.exp (-(435 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (435 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001117261139206414 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001117261139206414 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(435 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_436 :
    |(0.0010999396107533182 : ℝ) - Real.exp (-(436 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (436 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010999396107533182 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010999396107533182 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(436 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_437 :
    |(0.0010828866277077577 : ℝ) - Real.exp (-(437 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (437 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010828866277077577 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010828866277077577 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(437 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_438 :
    |(0.0010660980266590896 : ℝ) - Real.exp (-(438 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (438 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010660980266590896 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010660980266590896 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(438 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_439 :
    |(0.0010495697087443705 : ℝ) - Real.exp (-(439 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (439 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010495697087443705 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010495697087443705 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(439 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_440 :
    |(0.001033297638647637 : ℝ) - Real.exp (-(440 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (440 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001033297638647637 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001033297638647637 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(440 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_441 :
    |(0.0010172778436147007 : ℝ) - Real.exp (-(441 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (441 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010172778436147007 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010172778436147007 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(441 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_442 :
    |(0.0010015064124832178 : ℝ) - Real.exp (-(442 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (442 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0010015064124832178 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0010015064124832178 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(442 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_443 :
    |(0.0009859794947277968 : ℝ) - Real.exp (-(443 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (443 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0009859794947277968 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0009859794947277968 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(443 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_444 :
    |(0.0009706932995199089 : ℝ) - Real.exp (-(444 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (444 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0009706932995199089 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0009706932995199089 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(444 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_445 :
    |(0.000955644094802374 : ℝ) - Real.exp (-(445 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (445 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000955644094802374 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000955644094802374 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(445 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_446 :
    |(0.0009408282063781959 : ℝ) - Real.exp (-(446 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (446 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0009408282063781959 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0009408282063781959 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(446 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_447 :
    |(0.0009262420170135229 : ℝ) - Real.exp (-(447 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (447 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0009262420170135229 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0009262420170135229 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(447 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_448 :
    |(0.0009118819655545162 : ℝ) - Real.exp (-(448 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (448 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0009118819655545162 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0009118819655545162 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(448 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_449 :
    |(0.0008977445460579097 : ℝ) - Real.exp (-(449 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (449 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008977445460579097 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008977445460579097 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(449 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_450 :
    |(0.00088382630693505 : ℝ) - Real.exp (-(450 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (450 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00088382630693505 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00088382630693505 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(450 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_451 :
    |(0.0008701238501092051 : ℝ) - Real.exp (-(451 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (451 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008701238501092051 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008701238501092051 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(451 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_452 :
    |(0.0008566338301859405 : ℝ) - Real.exp (-(452 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (452 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008566338301859405 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008566338301859405 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(452 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_453 :
    |(0.0008433529536363545 : ℝ) - Real.exp (-(453 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (453 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008433529536363545 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008433529536363545 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(453 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_454 :
    |(0.0008302779779929784 : ℝ) - Real.exp (-(454 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (454 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008302779779929784 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008302779779929784 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(454 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_455 :
    |(0.0008174057110581422 : ℝ) - Real.exp (-(455 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (455 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008174057110581422 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008174057110581422 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(455 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_456 :
    |(0.0008047330101246132 : ℝ) - Real.exp (-(456 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (456 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0008047330101246132 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0008047330101246132 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(456 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_457 :
    |(0.000792256781208319 : ℝ) - Real.exp (-(457 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (457 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000792256781208319 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000792256781208319 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(457 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_458 :
    |(0.0007799739782929635 : ℝ) - Real.exp (-(458 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (458 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007799739782929635 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007799739782929635 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(458 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_459 :
    |(0.0007678816025863563 : ℝ) - Real.exp (-(459 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (459 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007678816025863563 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007678816025863563 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(459 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_460 :
    |(0.0007559767017882707 : ℝ) - Real.exp (-(460 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (460 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007559767017882707 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007559767017882707 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(460 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_461 :
    |(0.0007442563693696527 : ℝ) - Real.exp (-(461 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (461 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007442563693696527 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007442563693696527 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(461 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_462 :
    |(0.0007327177438630043 : ℝ) - Real.exp (-(462 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (462 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007327177438630043 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007327177438630043 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(462 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_463 :
    |(0.0007213580081637692 : ℝ) - Real.exp (-(463 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (463 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0007213580081637692 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0007213580081637692 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(463 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_464 :
    |(0.000710174388842549 : ℝ) - Real.exp (-(464 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (464 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000710174388842549 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000710174388842549 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(464 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_465 :
    |(0.000699164155467983 : ℝ) - Real.exp (-(465 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (465 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000699164155467983 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000699164155467983 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(465 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_466 :
    |(0.0006883246199401248 : ℝ) - Real.exp (-(466 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (466 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006883246199401248 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006883246199401248 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(466 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_467 :
    |(0.0006776531358341546 : ℝ) - Real.exp (-(467 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (467 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006776531358341546 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006776531358341546 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(467 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_468 :
    |(0.0006671470977542673 : ℝ) - Real.exp (-(468 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (468 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006671470977542673 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006671470977542673 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(468 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_469 :
    |(0.000656803940697575 : ℝ) - Real.exp (-(469 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (469 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000656803940697575 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000656803940697575 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(469 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_470 :
    |(0.0006466211394278742 : ℝ) - Real.exp (-(470 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (470 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006466211394278742 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006466211394278742 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(470 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_471 :
    |(0.0006365962078591196 : ℝ) - Real.exp (-(471 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (471 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006365962078591196 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006365962078591196 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(471 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_472 :
    |(0.0006267266984484576 : ℝ) - Real.exp (-(472 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (472 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006267266984484576 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006267266984484576 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(472 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_473 :
    |(0.0006170102015986695 : ℝ) - Real.exp (-(473 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (473 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006170102015986695 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006170102015986695 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(473 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_474 :
    |(0.0006074443450698789 : ℝ) - Real.exp (-(474 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (474 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0006074443450698789 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0006074443450698789 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(474 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_475 :
    |(0.0005980267934003796 : ℝ) - Real.exp (-(475 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (475 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005980267934003796 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005980267934003796 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(475 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_476 :
    |(0.0005887552473364432 : ℝ) - Real.exp (-(476 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (476 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005887552473364432 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005887552473364432 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(476 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_477 :
    |(0.0005796274432709663 : ℝ) - Real.exp (-(477 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (477 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005796274432709663 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005796274432709663 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(477 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_478 :
    |(0.0005706411526908208 : ℝ) - Real.exp (-(478 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (478 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005706411526908208 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005706411526908208 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(478 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_479 :
    |(0.0005617941816327723 : ℝ) - Real.exp (-(479 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (479 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005617941816327723 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005617941816327723 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(479 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_480 :
    |(0.0005530843701478336 : ℝ) - Real.exp (-(480 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (480 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005530843701478336 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005530843701478336 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(480 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_481 :
    |(0.0005445095917739226 : ℝ) - Real.exp (-(481 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (481 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005445095917739226 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005445095917739226 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(481 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_482 :
    |(0.0005360677530166963 : ℝ) - Real.exp (-(482 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (482 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005360677530166963 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005360677530166963 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(482 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_483 :
    |(0.0005277567928384327 : ℝ) - Real.exp (-(483 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (483 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005277567928384327 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005277567928384327 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(483 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_484 :
    |(0.0005195746821548384 : ℝ) - Real.exp (-(484 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (484 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005195746821548384 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005195746821548384 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(484 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_485 :
    |(0.0005115194233396561 : ℝ) - Real.exp (-(485 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (485 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005115194233396561 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005115194233396561 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(485 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_486 :
    |(0.0005035890497369525 : ℝ) - Real.exp (-(486 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (486 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0005035890497369525 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0005035890497369525 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(486 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_487 :
    |(0.0004957816251809691 : ℝ) - Real.exp (-(487 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (487 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004957816251809691 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004957816251809691 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(487 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_488 :
    |(0.000488095243523415 : ℝ) - Real.exp (-(488 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (488 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000488095243523415 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000488095243523415 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(488 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_489 :
    |(0.0004805280281680892 : ℝ) - Real.exp (-(489 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (489 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004805280281680892 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004805280281680892 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(489 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_490 :
    |(0.0004730781316127184 : ℝ) - Real.exp (-(490 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (490 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004730781316127184 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004730781316127184 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(490 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_491 :
    |(0.00046574373499789687 : ℝ) - Real.exp (-(491 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (491 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00046574373499789687 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00046574373499789687 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(491 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_492 :
    |(0.0004585230476630206 : ℝ) - Real.exp (-(492 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (492 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004585230476630206 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004585230476630206 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(492 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_493 :
    |(0.00045141430670910486 : ℝ) - Real.exp (-(493 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (493 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00045141430670910486 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00045141430670910486 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(493 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_494 :
    |(0.0004444157765683803 : ℝ) - Real.exp (-(494 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (494 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004444157765683803 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004444157765683803 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(494 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_495 :
    |(0.00043752574858056214 : ℝ) - Real.exp (-(495 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (495 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00043752574858056214 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00043752574858056214 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(495 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_496 :
    |(0.00043074254057568753 : ℝ) - Real.exp (-(496 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (496 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00043074254057568753 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00043074254057568753 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(496 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_497 :
    |(0.00042406449646342195 : ℝ) - Real.exp (-(497 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (497 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00042406449646342195 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00042406449646342195 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(497 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_498 :
    |(0.00041748998582873153 : ℝ) - Real.exp (-(498 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (498 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00041748998582873153 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00041748998582873153 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(498 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_499 :
    |(0.00041101740353382464 : ℝ) - Real.exp (-(499 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (499 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00041101740353382464 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00041101740353382464 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(499 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_500 :
    |(0.0004046451693262645 : ℝ) - Real.exp (-(500 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (500 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0004046451693262645 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0004046451693262645 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(500 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_501 :
    |(0.00039837172745315756 : ℝ) - Real.exp (-(501 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (501 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00039837172745315756 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00039837172745315756 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(501 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_502 :
    |(0.00039219554628132326 : ℝ) - Real.exp (-(502 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (502 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00039219554628132326 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00039219554628132326 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(502 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_503 :
    |(0.00038611511792335253 : ℝ) - Real.exp (-(503 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (503 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00038611511792335253 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00038611511792335253 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(503 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_504 :
    |(0.0003801289578694637 : ℝ) - Real.exp (-(504 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (504 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003801289578694637 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003801289578694637 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(504 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_505 :
    |(0.000374235604625066 : ℝ) - Real.exp (-(505 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (505 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.000374235604625066 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.000374235604625066 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(505 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_506 :
    |(0.0003684336193539422 : ℝ) - Real.exp (-(506 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (506 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003684336193539422 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003684336193539422 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(506 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_507 :
    |(0.00036272158552696295 : ℝ) - Real.exp (-(507 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (507 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00036272158552696295 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00036272158552696295 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(507 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_508 :
    |(0.0003570981085762476 : ℝ) - Real.exp (-(508 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (508 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003570981085762476 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003570981085762476 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(508 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_509 :
    |(0.0003515618155546862 : ℝ) - Real.exp (-(509 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (509 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003515618155546862 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003515618155546862 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(509 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_510 :
    |(0.0003461113548007411 : ℝ) - Real.exp (-(510 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (510 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003461113548007411 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003461113548007411 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(510 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_511 :
    |(0.0003407453956084444 : ℝ) - Real.exp (-(511 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (511 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0003407453956084444 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0003407453956084444 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(511 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_512 :
    |(0.00033546262790251185 : ℝ) - Real.exp (-(512 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (512 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00033546262790251185 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00033546262790251185 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(512 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

end HairSpec
