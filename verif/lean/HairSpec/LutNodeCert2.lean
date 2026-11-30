import HairSpec.LutNodeCertCommon

/-! Certified LUT nodes 2 of the fitted exp(-x) table. -/

namespace HairSpec

theorem lut_node_172 :
    |(0.0680508540250102 : ℝ) - Real.exp (-(172 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (172 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0680508540250102 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0680508540250102 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(172 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_173 :
    |(0.06699582332279769 : ℝ) - Real.exp (-(173 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (173 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.06699582332279769 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.06699582332279769 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(173 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_174 :
    |(0.06595714935553817 : ℝ) - Real.exp (-(174 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (174 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.06595714935553817 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.06595714935553817 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(174 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_175 :
    |(0.0649345785355609 : ℝ) - Real.exp (-(175 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (175 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0649345785355609 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0649345785355609 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(175 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_176 :
    |(0.06392786120670757 : ℝ) - Real.exp (-(176 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (176 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.06392786120670757 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.06392786120670757 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(176 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_177 :
    |(0.06293675158337987 : ℝ) - Real.exp (-(177 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (177 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.06293675158337987 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.06293675158337987 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(177 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_178 :
    |(0.061961007690531984 : ℝ) - Real.exp (-(178 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (178 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.061961007690531984 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.061961007690531984 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(178 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_179 :
    |(0.06100039130459344 : ℝ) - Real.exp (-(179 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (179 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.06100039130459344 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.06100039130459344 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(179 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_180 :
    |(0.060054667895307945 : ℝ) - Real.exp (-(180 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (180 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.060054667895307945 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.060054667895307945 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(180 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_181 :
    |(0.059123606568473756 : ℝ) - Real.exp (-(181 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (181 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.059123606568473756 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.059123606568473756 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(181 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_182 :
    |(0.058206980009571974 : ℝ) - Real.exp (-(182 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (182 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.058206980009571974 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.058206980009571974 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(182 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_183 :
    |(0.057304564428268645 : ℝ) - Real.exp (-(183 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (183 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.057304564428268645 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.057304564428268645 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(183 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_184 :
    |(0.05641613950377735 : ℝ) - Real.exp (-(184 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (184 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.05641613950377735 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.05641613950377735 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(184 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_185 :
    |(0.05554148833106887 : ℝ) - Real.exp (-(185 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (185 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.05554148833106887 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.05554148833106887 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(185 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_186 :
    |(0.05468039736791477 : ℝ) - Real.exp (-(186 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (186 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.05468039736791477 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.05468039736791477 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(186 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_187 :
    |(0.053832656382752 : ℝ) - Real.exp (-(187 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (187 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.053832656382752 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.053832656382752 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(187 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_188 :
    |(0.0529980584033558 : ℝ) - Real.exp (-(188 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (188 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0529980584033558 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0529980584033558 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(188 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_189 :
    |(0.05217639966630833 : ℝ) - Real.exp (-(189 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (189 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.05217639966630833 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.05217639966630833 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(189 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_190 :
    |(0.05136747956725073 : ℝ) - Real.exp (-(190 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (190 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.05136747956725073 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.05136747956725073 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(190 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_191 :
    |(0.050571100611906464 : ℝ) - Real.exp (-(191 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (191 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.050571100611906464 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.050571100611906464 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(191 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_192 :
    |(0.049787068367863944 : ℝ) - Real.exp (-(192 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (192 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.049787068367863944 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.049787068367863944 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(192 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_193 :
    |(0.049015191417106724 : ℝ) - Real.exp (-(193 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (193 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.049015191417106724 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.049015191417106724 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(193 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_194 :
    |(0.04825528130927965 : ℝ) - Real.exp (-(194 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (194 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04825528130927965 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04825528130927965 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(194 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_195 :
    |(0.04750715251567949 : ℝ) - Real.exp (-(195 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (195 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04750715251567949 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04750715251567949 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(195 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_196 :
    |(0.04677062238395898 : ℝ) - Real.exp (-(196 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (196 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04677062238395898 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04677062238395898 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(196 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_197 :
    |(0.04604551109353302 : ℝ) - Real.exp (-(197 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (197 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04604551109353302 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04604551109353302 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(197 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_198 :
    |(0.045331641611676264 : ℝ) - Real.exp (-(198 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (198 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.045331641611676264 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.045331641611676264 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(198 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_199 :
    |(0.04462883965030139 : ℝ) - Real.exp (-(199 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (199 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04462883965030139 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04462883965030139 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(199 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_200 :
    |(0.04393693362340742 : ℝ) - Real.exp (-(200 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (200 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04393693362340742 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04393693362340742 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(200 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_201 :
    |(0.043255754605187734 : ℝ) - Real.exp (-(201 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (201 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.043255754605187734 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.043255754605187734 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(201 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_202 :
    |(0.04258513628878761 : ℝ) - Real.exp (-(202 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (202 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04258513628878761 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04258513628878761 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(202 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_203 :
    |(0.04192491494570112 : ℝ) - Real.exp (-(203 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (203 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04192491494570112 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04192491494570112 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(203 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_204 :
    |(0.04127492938579755 : ℝ) - Real.exp (-(204 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (204 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04127492938579755 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04127492938579755 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(204 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_205 :
    |(0.040635020917967515 : ℝ) - Real.exp (-(205 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (205 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.040635020917967515 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.040635020917967515 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(205 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_206 :
    |(0.04000503331137926 : ℝ) - Real.exp (-(206 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (206 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.04000503331137926 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.04000503331137926 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(206 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_207 :
    |(0.039384812757335554 : ℝ) - Real.exp (-(207 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (207 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.039384812757335554 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.039384812757335554 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(207 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_208 :
    |(0.03877420783172201 : ℝ) - Real.exp (-(208 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (208 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03877420783172201 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03877420783172201 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(208 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_209 :
    |(0.03817306945803752 : ℝ) - Real.exp (-(209 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (209 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03817306945803752 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03817306945803752 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(209 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_210 :
    |(0.037581250870997916 : ℝ) - Real.exp (-(210 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (210 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.037581250870997916 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.037581250870997916 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(210 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_211 :
    |(0.03699860758070385 : ℝ) - Real.exp (-(211 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (211 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03699860758070385 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03699860758070385 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(211 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_212 :
    |(0.036424997337364234 : ℝ) - Real.exp (-(212 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (212 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.036424997337364234 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.036424997337364234 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(212 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_213 :
    |(0.035860280096566576 : ℝ) - Real.exp (-(213 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (213 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.035860280096566576 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.035860280096566576 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(213 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_214 :
    |(0.03530431798508576 : ℝ) - Real.exp (-(214 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (214 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03530431798508576 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03530431798508576 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(214 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_215 :
    |(0.034756975267222885 : ℝ) - Real.exp (-(215 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (215 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.034756975267222885 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.034756975267222885 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(215 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_216 :
    |(0.03421811831166603 : ℝ) - Real.exp (-(216 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (216 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03421811831166603 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03421811831166603 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(216 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_217 :
    |(0.03368761555886473 : ℝ) - Real.exp (-(217 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (217 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03368761555886473 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03368761555886473 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(217 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_218 :
    |(0.03316533748891029 : ℝ) - Real.exp (-(218 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (218 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03316533748891029 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03316533748891029 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(218 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_219 :
    |(0.03265115658991408 : ℝ) - Real.exp (-(219 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (219 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03265115658991408 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03265115658991408 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(219 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_220 :
    |(0.03214494732687607 : ℝ) - Real.exp (-(220 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (220 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03214494732687607 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03214494732687607 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(220 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_221 :
    |(0.03164658611103602 : ℝ) - Real.exp (-(221 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (221 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.03164658611103602 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.03164658611103602 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(221 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_222 :
    |(0.031155951269699805 : ℝ) - Real.exp (-(222 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (222 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.031155951269699805 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.031155951269699805 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(222 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_223 :
    |(0.030672923016533588 : ℝ) - Real.exp (-(223 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (223 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.030672923016533588 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.030672923016533588 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(223 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_224 :
    |(0.0301973834223185 : ℝ) - Real.exp (-(224 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (224 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0301973834223185 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0301973834223185 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(224 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_225 :
    |(0.02972921638615875 : ℝ) - Real.exp (-(225 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (225 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.02972921638615875 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.02972921638615875 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(225 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_226 :
    |(0.029268307607136092 : ℝ) - Real.exp (-(226 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (226 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.029268307607136092 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.029268307607136092 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(226 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_227 :
    |(0.028814544556403775 : ℝ) - Real.exp (-(227 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (227 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.028814544556403775 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.028814544556403775 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(227 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_228 :
    |(0.0283678164497131 : ℝ) - Real.exp (-(228 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (228 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0283678164497131 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0283678164497131 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(228 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_229 :
    |(0.027928014220365963 : ℝ) - Real.exp (-(229 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (229 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.027928014220365963 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.027928014220365963 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(229 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_230 :
    |(0.02749503049258667 : ℝ) - Real.exp (-(230 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (230 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.02749503049258667 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.02749503049258667 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(230 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_231 :
    |(0.027068759555306635 : ℝ) - Real.exp (-(231 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (231 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.027068759555306635 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.027068759555306635 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(231 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_232 :
    |(0.026649097336355485 : ℝ) - Real.exp (-(232 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (232 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.026649097336355485 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.026649097336355485 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(232 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_233 :
    |(0.026235941377052294 : ℝ) - Real.exp (-(233 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (233 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.026235941377052294 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.026235941377052294 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(233 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_234 :
    |(0.025829190807190754 : ℝ) - Real.exp (-(234 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (234 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.025829190807190754 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.025829190807190754 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(234 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_235 :
    |(0.025428746320412147 : ℝ) - Real.exp (-(235 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (235 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.025428746320412147 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.025428746320412147 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(235 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_236 :
    |(0.025034510149960148 : ℝ) - Real.exp (-(236 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (236 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.025034510149960148 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.025034510149960148 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(236 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_237 :
    |(0.024646386044811498 : ℝ) - Real.exp (-(237 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (237 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.024646386044811498 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.024646386044811498 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(237 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_238 :
    |(0.02426427924617674 : ℝ) - Real.exp (-(238 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (238 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.02426427924617674 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.02426427924617674 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(238 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_239 :
    |(0.023888096464365276 : ℝ) - Real.exp (-(239 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (239 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.023888096464365276 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.023888096464365276 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(239 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_240 :
    |(0.023517745856009107 : ℝ) - Real.exp (-(240 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (240 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.023517745856009107 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.023517745856009107 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(240 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_241 :
    |(0.023153137001639675 : ℝ) - Real.exp (-(241 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (241 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.023153137001639675 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.023153137001639675 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(241 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_242 :
    |(0.022794180883612344 : ℝ) - Real.exp (-(242 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (242 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.022794180883612344 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.022794180883612344 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(242 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_243 :
    |(0.022440789864373145 : ℝ) - Real.exp (-(243 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (243 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.022440789864373145 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.022440789864373145 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(243 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_244 :
    |(0.022092877665062443 : ℝ) - Real.exp (-(244 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (244 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.022092877665062443 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.022092877665062443 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(244 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_245 :
    |(0.021750359344450344 : ℝ) - Real.exp (-(245 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (245 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.021750359344450344 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.021750359344450344 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(245 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_246 :
    |(0.021413151278198653 : ℝ) - Real.exp (-(246 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (246 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.021413151278198653 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.021413151278198653 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(246 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_247 :
    |(0.02108117113844438 : ℝ) - Real.exp (-(247 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (247 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.02108117113844438 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.02108117113844438 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(247 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_248 :
    |(0.020754337873699742 : ℝ) - Real.exp (-(248 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (248 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.020754337873699742 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.020754337873699742 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(248 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_249 :
    |(0.0204325716890638 : ℝ) - Real.exp (-(249 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (249 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.0204325716890638 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.0204325716890638 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(249 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_250 :
    |(0.02011579402674089 : ℝ) - Real.exp (-(250 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (250 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.02011579402674089 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.02011579402674089 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(250 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_251 :
    |(0.019803927546861083 : ℝ) - Real.exp (-(251 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (251 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.019803927546861083 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.019803927546861083 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(251 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_252 :
    |(0.019496896108597995 : ℝ) - Real.exp (-(252 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (252 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.019496896108597995 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.019496896108597995 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(252 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_253 :
    |(0.019194624751579337 : ℝ) - Real.exp (-(253 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (253 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.019194624751579337 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.019194624751579337 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(253 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_254 :
    |(0.018897039677585683 : ℝ) - Real.exp (-(254 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (254 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.018897039677585683 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.018897039677585683 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(254 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_255 :
    |(0.018604068232532935 : ℝ) - Real.exp (-(255 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (255 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.018604068232532935 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.018604068232532935 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(255 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_256 :
    |(0.01831563888873418 : ℝ) - Real.exp (-(256 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (256 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.01831563888873418 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.01831563888873418 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(256 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

theorem lut_node_257 :
    |(0.018031681227436498 : ℝ) - Real.exp (-(257 : ℝ) / 64)| ≤ (1 : ℝ) / 10^10 := by
  let r : ℝ := (257 : ℝ) / 512
  let S : ℝ := ∑ m ∈ Finset.range 16, ((-r) ^ m) / (m.factorial : ℝ)
  have hb := Real.exp_bound (x := -r) (by norm_num [r]) (n := 16) (by norm_num)
  have htail : |(-r)| ^ 16 * ((17 : ℕ) / ((16).factorial * 16) : ℝ) ≤
      (1 : ℝ) / 10^12 := by norm_num [r, Nat.factorial]
  have hbound : |Real.exp (-r) - S| ≤ (1 : ℝ) / 10^12 := by
    simpa [S] using hb.trans htail
  have hS0 : 0 ≤ S := by norm_num [S, r, Finset.sum_range_succ]
  have hS1 : S ≤ 1 := by norm_num [S, r, Finset.sum_range_succ]
  have hnode : |(0.018031681227436498 : ℝ) - S ^ 8| ≤ (1 : ℝ) / 10^11 := by
    norm_num [S, r, Finset.sum_range_succ]
  have h := exp_node_cert r (by norm_num [r]) (0.018031681227436498 : ℝ)
    ((1 : ℝ) / 10^11) ((1 : ℝ) / 10^12) S (by norm_num) hbound hS0 hS1 hnode
  have hr : -(257 : ℝ) / 64 = -8 * r := by norm_num [r]
  rw [hr]
  linarith

end HairSpec
