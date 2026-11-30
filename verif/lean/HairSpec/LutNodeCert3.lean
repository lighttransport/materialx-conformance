import HairSpec.LutNodeCertCommon

/-! Certified LUT nodes 3 of the fitted exp(-x) table. -/

namespace HairSpec

theorem lut_node_258 :
    |(0.01775212592162854 : ℝ) - Real.exp (-(258 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (258 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.01775212592162854 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.01775212592162854 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(258 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_259 :
    |(0.01747690471911465 : ℝ) - Real.exp (-(259 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (259 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.01747690471911465 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.01747690471911465 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(259 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_260 :
    |(0.017205950425851383 : ℝ) - Real.exp (-(260 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (260 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.017205950425851383 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.017205950425851383 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(260 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_261 :
    |(0.016939196889542374 : ℝ) - Real.exp (-(261 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (261 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.016939196889542374 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.016939196889542374 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(261 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_262 :
    |(0.016676578983487567 : ℝ) - Real.exp (-(262 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (262 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.016676578983487567 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.016676578983487567 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(262 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_263 :
    |(0.016418032590682783 : ℝ) - Real.exp (-(263 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (263 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.016418032590682783 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.016418032590682783 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(263 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_264 :
    |(0.016163494588165874 : ℝ) - Real.exp (-(264 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (264 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.016163494588165874 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.016163494588165874 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(264 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_265 :
    |(0.015912902831605506 : ℝ) - Real.exp (-(265 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (265 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.015912902831605506 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.015912902831605506 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(265 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_266 :
    |(0.015666196140128895 : ℝ) - Real.exp (-(266 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (266 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.015666196140128895 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.015666196140128895 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(266 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_267 :
    |(0.015423314281384779 : ℝ) - Real.exp (-(267 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (267 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.015423314281384779 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.015423314281384779 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(267 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_268 :
    |(0.015184197956837946 : ℝ) - Real.exp (-(268 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (268 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.015184197956837946 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.015184197956837946 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(268 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_269 :
    |(0.014948788787291759 : ℝ) - Real.exp (-(269 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (269 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.014948788787291759 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.014948788787291759 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(269 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_270 :
    |(0.014717029298635137 : ℝ) - Real.exp (-(270 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (270 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.014717029298635137 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.014717029298635137 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(270 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_271 :
    |(0.014488862907810497 : ℝ) - Real.exp (-(271 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (271 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.014488862907810497 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.014488862907810497 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(271 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_272 :
    |(0.014264233908999256 : ℝ) - Real.exp (-(272 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (272 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.014264233908999256 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.014264233908999256 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(272 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_273 :
    |(0.014043087460021496 : ℝ) - Real.exp (-(273 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (273 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.014043087460021496 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.014043087460021496 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(273 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_274 :
    |(0.013825369568946493 : ℝ) - Real.exp (-(274 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (274 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.013825369568946493 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.013825369568946493 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(274 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_275 :
    |(0.013611027080910821 : ℝ) - Real.exp (-(275 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (275 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.013611027080910821 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.013611027080910821 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(275 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_276 :
    |(0.013400007665140828 : ℝ) - Real.exp (-(276 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (276 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.013400007665140828 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.013400007665140828 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(276 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_277 :
    |(0.013192259802176308 : ℝ) - Real.exp (-(277 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (277 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.013192259802176308 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.013192259802176308 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(277 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_278 :
    |(0.012987732771292249 : ℝ) - Real.exp (-(278 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (278 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012987732771292249 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012987732771292249 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(278 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_279 :
    |(0.012786376638115597 : ℝ) - Real.exp (-(279 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (279 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012786376638115597 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012786376638115597 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(279 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_280 :
    |(0.012588142242433998 : ℝ) - Real.exp (-(280 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (280 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012588142242433998 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012588142242433998 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(280 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_281 :
    |(0.012392981186193544 : ℝ) - Real.exp (-(281 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (281 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012392981186193544 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012392981186193544 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(281 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_282 :
    |(0.012200845821682604 : ℝ) - Real.exp (-(282 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (282 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012200845821682604 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012200845821682604 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(282 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_283 :
    |(0.012011689239898848 : ℝ) - Real.exp (-(283 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (283 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.012011689239898848 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.012011689239898848 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(283 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_284 :
    |(0.011825465259096618 : ℝ) - Real.exp (-(284 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (284 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.011825465259096618 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.011825465259096618 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(284 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_285 :
    |(0.011642128413511858 : ℝ) - Real.exp (-(285 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (285 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.011642128413511858 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.011642128413511858 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(285 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_286 :
    |(0.011461633942261852 : ℝ) - Real.exp (-(286 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (286 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.011461633942261852 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.011461633942261852 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(286 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_287 :
    |(0.011283937778417047 : ℝ) - Real.exp (-(287 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (287 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.011283937778417047 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.011283937778417047 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(287 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_288 :
    |(0.011108996538242306 : ℝ) - Real.exp (-(288 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (288 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.011108996538242306 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.011108996538242306 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(288 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_289 :
    |(0.010936767510604966 : ℝ) - Real.exp (-(289 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (289 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010936767510604966 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010936767510604966 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(289 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_290 :
    |(0.010767208646547101 : ℝ) - Real.exp (-(290 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (290 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010767208646547101 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010767208646547101 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(290 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_291 :
    |(0.010600278549019446 : ℝ) - Real.exp (-(291 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (291 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010600278549019446 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010600278549019446 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(291 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_292 :
    |(0.010435936462774504 : ℝ) - Real.exp (-(292 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (292 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010435936462774504 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010435936462774504 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(292 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_293 :
    |(0.010274142264416326 : ℝ) - Real.exp (-(293 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (293 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010274142264416326 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010274142264416326 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(293 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_294 :
    |(0.010114856452604551 : ℝ) - Real.exp (-(294 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (294 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.010114856452604551 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.010114856452604551 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(294 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_295 :
    |(0.009958040138410345 : ℝ) - Real.exp (-(295 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (295 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.009958040138410345 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.009958040138410345 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(295 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_296 :
    |(0.009803655035821828 : ℝ) - Real.exp (-(296 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (296 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.009803655035821828 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.009803655035821828 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(296 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_297 :
    |(0.00965166345239672 : ℝ) - Real.exp (-(297 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (297 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00965166345239672 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00965166345239672 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(297 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_298 :
    |(0.00950202828005989 : ℝ) - Real.exp (-(298 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (298 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00950202828005989 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00950202828005989 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(298 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_299 :
    |(0.00935471298604359 : ℝ) - Real.exp (-(299 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (299 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00935471298604359 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00935471298604359 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(299 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_300 :
    |(0.00920968160396814 : ℝ) - Real.exp (-(300 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (300 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00920968160396814 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00920968160396814 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(300 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_301 :
    |(0.009066898725060888 : ℝ) - Real.exp (-(301 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (301 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.009066898725060888 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.009066898725060888 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(301 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_302 :
    |(0.008926329489511324 : ℝ) - Real.exp (-(302 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (302 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008926329489511324 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008926329489511324 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(302 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_303 :
    |(0.008787939577960206 : ℝ) - Real.exp (-(303 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (303 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008787939577960206 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008787939577960206 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(303 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_304 :
    |(0.008651695203120634 : ℝ) - Real.exp (-(304 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (304 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008651695203120634 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008651695203120634 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(304 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_305 :
    |(0.008517563101529048 : ℝ) - Real.exp (-(305 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (305 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008517563101529048 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008517563101529048 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(305 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_306 :
    |(0.008385510525424083 : ℝ) - Real.exp (-(306 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (306 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008385510525424083 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008385510525424083 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(306 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_307 :
    |(0.00825550523475136 : ℝ) - Real.exp (-(307 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (307 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00825550523475136 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00825550523475136 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(307 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_308 :
    |(0.008127515489292211 : ℝ) - Real.exp (-(308 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (308 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.008127515489292211 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.008127515489292211 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(308 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_309 :
    |(0.00800151004091445 : ℝ) - Real.exp (-(309 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (309 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00800151004091445 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00800151004091445 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(309 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_310 :
    |(0.007877458125943277 : ℝ) - Real.exp (-(310 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (310 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007877458125943277 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007877458125943277 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(310 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_311 :
    |(0.0077553294576504575 : ℝ) - Real.exp (-(311 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (311 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0077553294576504575 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0077553294576504575 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(311 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_312 :
    |(0.007635094218859962 : ℝ) - Real.exp (-(312 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (312 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007635094218859962 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007635094218859962 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(312 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_313 :
    |(0.007516723054668224 : ℝ) - Real.exp (-(313 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (313 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007516723054668224 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007516723054668224 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(313 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_314 :
    |(0.0074001870652772766 : ℝ) - Real.exp (-(314 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (314 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0074001870652772766 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0074001870652772766 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(314 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_315 :
    |(0.007285457798938988 : ℝ) - Real.exp (-(315 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (315 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007285457798938988 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007285457798938988 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(315 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_316 :
    |(0.007172507245008699 : ℝ) - Real.exp (-(316 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (316 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007172507245008699 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007172507245008699 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(316 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_317 :
    |(0.007061307827106542 : ℝ) - Real.exp (-(317 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (317 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.007061307827106542 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.007061307827106542 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(317 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_318 :
    |(0.006951832396384793 : ℝ) - Real.exp (-(318 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (318 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006951832396384793 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006951832396384793 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(318 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_319 :
    |(0.0068440542248995985 : ℝ) - Real.exp (-(319 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (319 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0068440542248995985 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0068440542248995985 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(319 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_320 :
    |(0.006737946999085467 : ℝ) - Real.exp (-(320 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (320 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006737946999085467 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006737946999085467 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(320 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_321 :
    |(0.006633484813330926 : ℝ) - Real.exp (-(321 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (321 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006633484813330926 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006633484813330926 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(321 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_322 :
    |(0.006530642163653784 : ℝ) - Real.exp (-(322 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (322 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006530642163653784 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006530642163653784 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(322 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_323 :
    |(0.006429393941474441 : ℝ) - Real.exp (-(323 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (323 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006429393941474441 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006429393941474441 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(323 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_324 :
    |(0.006329715427485747 : ℝ) - Real.exp (-(324 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (324 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006329715427485747 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006329715427485747 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(324 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_325 :
    |(0.006231582285617883 : ℝ) - Real.exp (-(325 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (325 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006231582285617883 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006231582285617883 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(325 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_326 :
    |(0.006134970557096825 : ℝ) - Real.exp (-(326 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (326 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.006134970557096825 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.006134970557096825 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(326 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_327 :
    |(0.00603985665459491 : ℝ) - Real.exp (-(327 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (327 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00603985665459491 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00603985665459491 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(327 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_328 :
    |(0.005946217356472094 : ℝ) - Real.exp (-(328 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (328 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005946217356472094 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005946217356472094 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(328 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_329 :
    |(0.0058540298011064956 : ℝ) - Real.exp (-(329 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (329 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0058540298011064956 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0058540298011064956 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(329 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_330 :
    |(0.005763271481312824 : ℝ) - Real.exp (-(330 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (330 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005763271481312824 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005763271481312824 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(330 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_331 :
    |(0.0056739202388473575 : ℝ) - Real.exp (-(331 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (331 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0056739202388473575 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0056739202388473575 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(331 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_332 :
    |(0.0055859542589981 : ℝ) - Real.exp (-(332 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (332 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0055859542589981 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0055859542589981 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(332 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_333 :
    |(0.005499352065258816 : ℝ) - Real.exp (-(333 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (333 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005499352065258816 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005499352065258816 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(333 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_334 :
    |(0.0054140925140856375 : ℝ) - Real.exp (-(334 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (334 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0054140925140856375 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0054140925140856375 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(334 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_335 :
    |(0.005330154789734964 : ℝ) - Real.exp (-(335 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (335 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005330154789734964 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005330154789734964 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(335 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_336 :
    |(0.005247518399181385 : ℝ) - Real.exp (-(336 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (336 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005247518399181385 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005247518399181385 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(336 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_337 :
    |(0.0051661631671143975 : ℝ) - Real.exp (-(337 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (337 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0051661631671143975 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0051661631671143975 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(337 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_338 :
    |(0.005086069231012701 : ℝ) - Real.exp (-(338 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (338 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005086069231012701 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005086069231012701 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(338 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_339 :
    |(0.005007217036294841 : ℝ) - Real.exp (-(339 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (339 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.005007217036294841 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.005007217036294841 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(339 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_340 :
    |(0.004929587331545052 : ℝ) - Real.exp (-(340 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (340 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004929587331545052 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004929587331545052 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(340 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_341 :
    |(0.004853161163813102 : ℝ) - Real.exp (-(341 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (341 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004853161163813102 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004853161163813102 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(341 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_342 :
    |(0.00477791987398702 : ℝ) - Real.exp (-(342 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (342 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.00477791987398702 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.00477791987398702 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(342 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_343 :
    |(0.004703845092237552 : ℝ) - Real.exp (-(343 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (343 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.004703845092237552 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.004703845092237552 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(343 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

end HairSpec
