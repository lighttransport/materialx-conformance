import HairSpec.LutNodeCertCommon

/-! Certified LUT nodes 4 of the fitted exp(-x) table. -/

namespace HairSpec

theorem lut_node_344 :
    |(0.004630918733533246 : ℝ) - Real.exp (-(344 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (344 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004630918733533246 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004630918733533246 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(344 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_345 :
    |(0.004559122993225079 : ℝ) - Real.exp (-(345 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (345 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004559122993225079 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004559122993225079 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(345 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_346 :
    |(0.004488440342699523 : ℝ) - Real.exp (-(346 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (346 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004488440342699523 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004488440342699523 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(346 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_347 :
    |(0.004418853525099015 : ℝ) - Real.exp (-(347 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (347 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004418853525099015 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004418853525099015 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(347 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_348 :
    |(0.004350345551108769 : ℝ) - Real.exp (-(348 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (348 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004350345551108769 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004350345551108769 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(348 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_349 :
    |(0.004282899694808913 : ℝ) - Real.exp (-(349 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (349 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004282899694808913 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004282899694808913 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(349 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_350 :
    |(0.004216499489590926 : ℝ) - Real.exp (-(350 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (350 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004216499489590926 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004216499489590926 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(350 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_351 :
    |(0.004151128724137389 : ℝ) - Real.exp (-(351 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (351 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004151128724137389 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004151128724137389 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(351 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_352 :
    |(0.004086771438464067 : ℝ) - Real.exp (-(352 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (352 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004086771438464067 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004086771438464067 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(352 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_353 :
    |(0.0040234119200233415 : ℝ) - Real.exp (-(353 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (353 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0040234119200233415 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0040234119200233415 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(353 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_354 :
    |(0.003961034699868069 : ℝ) - Real.exp (-(354 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (354 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003961034699868069 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003961034699868069 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(354 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_355 :
    |(0.0038996245488749012 : ℝ) - Real.exp (-(355 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (355 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0038996245488749012 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0038996245488749012 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(355 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_356 :
    |(0.0038391664740261636 : ℝ) - Real.exp (-(356 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (356 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0038391664740261636 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0038391664740261636 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(356 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_357 :
    |(0.0037796457147493746 : ℝ) - Real.exp (-(357 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (357 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0037796457147493746 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0037796457147493746 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(357 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_358 :
    |(0.0037210477393135196 : ℝ) - Real.exp (-(358 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (358 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0037210477393135196 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0037210477393135196 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(358 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_359 :
    |(0.0036633582412811897 : ℝ) - Real.exp (-(359 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (359 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0036633582412811897 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0036633582412811897 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(359 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_360 :
    |(0.0036065631360157305 : ℝ) - Real.exp (-(360 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (360 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0036065631360157305 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0036065631360157305 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(360 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_361 :
    |(0.003550648557242539 : ℝ) - Real.exp (-(361 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (361 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003550648557242539 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003550648557242539 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(361 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_362 :
    |(0.0034956008536636734 : ℝ) - Real.exp (-(362 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (362 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0034956008536636734 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0034956008536636734 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(362 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_363 :
    |(0.0034414065856249506 : ℝ) - Real.exp (-(363 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (363 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0034414065856249506 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0034414065856249506 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(363 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_364 :
    |(0.0033880525218347116 : ℝ) - Real.exp (-(364 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (364 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0033880525218347116 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0033880525218347116 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(364 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_365 :
    |(0.0033355256361334625 : ℝ) - Real.exp (-(365 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (365 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0033355256361334625 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0033355256361334625 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(365 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_366 :
    |(0.003283813104313592 : ℝ) - Real.exp (-(366 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (366 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003283813104313592 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003283813104313592 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(366 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_367 :
    |(0.003232902300988401 : ℝ) - Real.exp (-(367 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (367 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003232902300988401 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003232902300988401 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(367 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_368 :
    |(0.003182780796509667 : ℝ) - Real.exp (-(368 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (368 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003182780796509667 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003182780796509667 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(368 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_369 :
    |(0.003133436353933003 : ℝ) - Real.exp (-(369 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (369 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003133436353933003 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003133436353933003 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(369 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_370 :
    |(0.0030848569260302594 : ℝ) - Real.exp (-(370 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (370 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0030848569260302594 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0030848569260302594 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(370 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_371 :
    |(0.003037030652348247 : ℝ) - Real.exp (-(371 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (371 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.003037030652348247 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.003037030652348247 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(371 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_372 :
    |(0.0029899458563130603 : ℝ) - Real.exp (-(372 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (372 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0029899458563130603 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0029899458563130603 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(372 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_373 :
    |(0.0029435910423792925 : ℝ) - Real.exp (-(373 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (373 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0029435910423792925 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0029435910423792925 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(373 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_374 :
    |(0.00289795489322345 : ℝ) - Real.exp (-(374 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (374 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00289795489322345 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00289795489322345 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(374 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_375 :
    |(0.002853026266980875 : ℝ) - Real.exp (-(375 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (375 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002853026266980875 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002853026266980875 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(375 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_376 :
    |(0.0028087941945255128 : ℝ) - Real.exp (-(376 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (376 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0028087941945255128 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0028087941945255128 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(376 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_377 :
    |(0.0027652478767918433 : ℝ) - Real.exp (-(377 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (377 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0027652478767918433 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0027652478767918433 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(377 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_378 :
    |(0.00272237668213834 : ℝ) - Real.exp (-(378 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (378 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00272237668213834 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00272237668213834 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(378 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_379 :
    |(0.002680170143751801 : ℝ) - Real.exp (-(379 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (379 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002680170143751801 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002680170143751801 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(379 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_380 :
    |(0.0026386179570919216 : ℝ) - Real.exp (-(380 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (380 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0026386179570919216 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0026386179570919216 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(380 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_381 :
    |(0.0025977099773754862 : ℝ) - Real.exp (-(381 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (381 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0025977099773754862 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0025977099773754862 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(381 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_382 :
    |(0.0025574362170995664 : ℝ) - Real.exp (-(382 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (382 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0025574362170995664 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0025574362170995664 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(382 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_383 :
    |(0.0025177868436031133 : ℝ) - Real.exp (-(383 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (383 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0025177868436031133 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0025177868436031133 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(383 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_384 :
    |(0.0024787521766663585 : ℝ) - Real.exp (-(384 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (384 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0024787521766663585 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0024787521766663585 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(384 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_385 :
    |(0.0024403226861474305 : ℝ) - Real.exp (-(385 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (385 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0024403226861474305 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0024403226861474305 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(385 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_386 :
    |(0.002402488989655613 : ℝ) - Real.exp (-(386 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (386 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002402488989655613 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002402488989655613 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(386 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_387 :
    |(0.0023652418502606745 : ℝ) - Real.exp (-(387 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (387 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0023652418502606745 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0023652418502606745 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(387 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_388 :
    |(0.0023285721742377138 : ℝ) - Real.exp (-(388 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (388 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0023285721742377138 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0023285721742377138 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(388 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_389 :
    |(0.002292471008846966 : ℝ) - Real.exp (-(389 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (389 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002292471008846966 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002292471008846966 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(389 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_390 :
    |(0.002256929540148032 : ℝ) - Real.exp (-(390 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (390 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002256929540148032 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002256929540148032 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(390 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_391 :
    |(0.0022219390908479924 : ℝ) - Real.exp (-(391 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (391 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0022219390908479924 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0022219390908479924 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(391 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_392 :
    |(0.002187491118182885 : ℝ) - Real.exp (-(392 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (392 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002187491118182885 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002187491118182885 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(392 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_393 :
    |(0.002153577211832027 : ℝ) - Real.exp (-(393 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (393 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002153577211832027 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002153577211832027 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(393 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_394 :
    |(0.0021201890918646723 : ℝ) - Real.exp (-(394 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (394 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0021201890918646723 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0021201890918646723 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(394 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_395 :
    |(0.0020873186067185026 : ℝ) - Real.exp (-(395 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (395 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0020873186067185026 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0020873186067185026 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(395 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_396 :
    |(0.002054957731209459 : ℝ) - Real.exp (-(396 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (396 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.002054957731209459 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.002054957731209459 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(396 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_397 :
    |(0.00202309856457243 : ℝ) - Real.exp (-(397 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (397 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00202309856457243 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00202309856457243 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(397 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_398 :
    |(0.0019917333285323136 : ℝ) - Real.exp (-(398 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (398 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0019917333285323136 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0019917333285323136 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(398 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_399 :
    |(0.0019608543654049855 : ℝ) - Real.exp (-(399 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (399 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0019608543654049855 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0019608543654049855 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(399 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_400 :
    |(0.0019304541362277093 : ℝ) - Real.exp (-(400 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (400 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0019304541362277093 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0019304541362277093 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(400 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_401 :
    |(0.001900525218918533 : ℝ) - Real.exp (-(401 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (401 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001900525218918533 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001900525218918533 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(401 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_402 :
    |(0.0018710603064642196 : ℝ) - Real.exp (-(402 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (402 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0018710603064642196 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0018710603064642196 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(402 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_403 :
    |(0.0018420522051362717 : ℝ) - Real.exp (-(403 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (403 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0018420522051362717 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0018420522051362717 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(403 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_404 :
    |(0.0018134938327346152 : ℝ) - Real.exp (-(404 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (404 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0018134938327346152 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0018134938327346152 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(404 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_405 :
    |(0.0017853782168585108 : ℝ) - Real.exp (-(405 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (405 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0017853782168585108 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0017853782168585108 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(405 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_406 :
    |(0.0017576984932042732 : ℝ) - Real.exp (-(406 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (406 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0017576984932042732 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0017576984932042732 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(406 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_407 :
    |(0.001730447903889382 : ℝ) - Real.exp (-(407 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (407 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001730447903889382 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001730447903889382 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(407 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_408 :
    |(0.001703619795802574 : ℝ) - Real.exp (-(408 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (408 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001703619795802574 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001703619795802574 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(408 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_409 :
    |(0.0016772076189795154 : ℝ) - Real.exp (-(409 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (409 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0016772076189795154 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0016772076189795154 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(409 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_410 :
    |(0.0016512049250036575 : ℝ) - Real.exp (-(410 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (410 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0016512049250036575 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0016512049250036575 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(410 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_411 :
    |(0.0016256053654318836 : ℝ) - Real.exp (-(411 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (411 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0016256053654318836 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0016256053654318836 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(411 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_412 :
    |(0.0016004026902445643 : ℝ) - Real.exp (-(412 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (412 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0016004026902445643 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0016004026902445643 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(412 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_413 :
    |(0.0015755907463196439 : ℝ) - Real.exp (-(413 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (413 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0015755907463196439 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0015755907463196439 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(413 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_414 :
    |(0.0015511634759303816 : ℝ) - Real.exp (-(414 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (414 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0015511634759303816 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0015511634759303816 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(414 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_415 :
    |(0.0015271149152663852 : ℝ) - Real.exp (-(415 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (415 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0015271149152663852 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0015271149152663852 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(415 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_416 :
    |(0.0015034391929775724 : ℝ) - Real.exp (-(416 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (416 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0015034391929775724 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0015034391929775724 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(416 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_417 :
    |(0.0014801305287407067 : ℝ) - Real.exp (-(417 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (417 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0014801305287407067 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0014801305287407067 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(417 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_418 :
    |(0.001457183231848157 : ℝ) - Real.exp (-(418 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (418 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001457183231848157 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001457183231848157 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(418 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_419 :
    |(0.0014345916998185365 : ℝ) - Real.exp (-(419 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (419 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0014345916998185365 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0014345916998185365 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(419 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_420 :
    |(0.0014123504170288816 : ℝ) - Real.exp (-(420 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (420 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0014123504170288816 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0014123504170288816 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(420 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_421 :
    |(0.0013904539533680367 : ℝ) - Real.exp (-(421 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (421 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0013904539533680367 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0013904539533680367 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(421 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_422 :
    |(0.0013688969629109165 : ℝ) - Real.exp (-(422 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (422 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0013688969629109165 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0013688969629109165 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(422 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_423 :
    |(0.001347674182613322 : ℝ) - Real.exp (-(423 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (423 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001347674182613322 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001347674182613322 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(423 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_424 :
    |(0.0013267804310269915 : ℝ) - Real.exp (-(424 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (424 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0013267804310269915 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0013267804310269915 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(424 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_425 :
    |(0.0013062106070345731 : ℝ) - Real.exp (-(425 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (425 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0013062106070345731 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0013062106070345731 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(425 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_426 :
    |(0.001285959688604209 : ℝ) - Real.exp (-(426 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (426 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.001285959688604209 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.001285959688604209 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(426 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_427 :
    |(0.0012660227315634282 : ℝ) - Real.exp (-(427 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (427 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0012660227315634282 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0012660227315634282 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(427 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_428 :
    |(0.0012463948683920495 : ℝ) - Real.exp (-(428 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (428 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0012463948683920495 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0012463948683920495 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(428 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_429 :
    |(0.0012270713070337978 : ℝ) - Real.exp (-(429 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (429 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0012270713070337978 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0012270713070337978 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(429 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

end HairSpec
