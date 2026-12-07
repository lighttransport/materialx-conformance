import HairSpec.TiltFurnaceData

/-!
# Kernel-checked chunks of the tilted white-furnace certificate

Generated from `gridLo` / `gridHi` evaluations (50 cells per chunk, values rounded
outward to `10⁻¹²`); each chunk is checked by `decide +kernel` and the chunks are
concatenated with `chunkLo_append` / `chunkHi_append`.
-/

namespace HairSpec.TiltQ

set_option maxRecDepth 100000 in
theorem cR_lo_0 : chunkLo LR 200 (-145) 50 (45526146683 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_1 : chunkLo LR 200 (-95) 50 (77158325943 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_2 : chunkLo LR 200 (-45) 50 (114158167477 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_3 : chunkLo LR 200 (5) 50 (5182983163 / 25000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_4 : chunkLo LR 200 (55) 50 (67160156209 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_5 : chunkLo LR 200 (105) 50 (71472215493 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_6 : chunkLo LR 200 (155) 50 (32677681217 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_7 : chunkLo LR 200 (205) 50 (1377264439 / 125000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_lo_8 : chunkLo LR 200 (255) 20 (30011851 / 40000000000 : ℚ) = true := by
  decide +kernel

theorem gR_lo : gridOK LR 200 (-145) 420 = true ∧ (442858540479 / 500000000000 : ℚ) ≤ gridLo LR 200 (-145) 420 := by
  have h := (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_0)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_1)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_2)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_3)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_4)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_5)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_6)
    (chunkLo_append (by norm_num) (chunkLo_spec cR_lo_7)
    (chunkLo_spec cR_lo_8)))))))))
  exact ⟨h.1, by refine le_trans ?_ h.2; norm_num⟩

set_option maxRecDepth 100000 in
theorem cR_hi_0 : chunkHi LR 200 (-146) 50 (22848590367 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_1 : chunkHi LR 200 (-96) 50 (155336230577 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_2 : chunkHi LR 200 (-46) 50 (230365370291 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_3 : chunkHi LR 200 (4) 50 (210934102689 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_4 : chunkHi LR 200 (54) 50 (34473478367 / 250000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_5 : chunkHi LR 200 (104) 50 (36853834041 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_6 : chunkHi LR 200 (154) 50 (6775787413 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_7 : chunkHi LR 200 (204) 50 (11662080343 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cR_hi_8 : chunkHi LR 200 (254) 22 (183805617 / 200000000000 : ℚ) = true := by
  decide +kernel

theorem gR_hi : gridOK LR 200 (-146) 422 = true ∧ gridHi LR 200 (-146) 422 ≤ (450197255667 / 500000000000 : ℚ) := by
  have h := (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_0)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_1)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_2)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_3)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_4)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_5)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_6)
    (chunkHi_append (by norm_num) (chunkHi_spec cR_hi_7)
    (chunkHi_spec cR_hi_8)))))))))
  exact ⟨h.1, by refine le_trans h.2 ?_; norm_num⟩

set_option maxRecDepth 100000 in
theorem cTT_lo_0 : chunkLo LTT 400 (-468) 50 (5748334371 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_1 : chunkLo LTT 400 (-418) 50 (10166063633 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_2 : chunkLo LTT 400 (-368) 50 (20429720157 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_3 : chunkLo LTT 400 (-318) 50 (34795676747 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_4 : chunkLo LTT 400 (-268) 50 (53821274399 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_5 : chunkLo LTT 400 (-218) 50 (37680273649 / 250000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_6 : chunkLo LTT 400 (-168) 50 (1441311571 / 7812500000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_7 : chunkLo LTT 400 (-118) 50 (37763328123 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_8 : chunkLo LTT 400 (-68) 50 (31219053373 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_9 : chunkLo LTT 400 (-18) 50 (10322334999 / 100000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_10 : chunkLo LTT 400 (32) 50 (11151052347 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_11 : chunkLo LTT 400 (82) 50 (25920588537 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_12 : chunkLo LTT 400 (132) 50 (10989688003 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_13 : chunkLo LTT 400 (182) 50 (4419658629 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_14 : chunkLo LTT 400 (232) 50 (330604719 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_15 : chunkLo LTT 400 (282) 50 (17982299 / 40000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_lo_16 : chunkLo LTT 400 (332) 9 (431911 / 50000000000 : ℚ) = true := by
  decide +kernel

theorem gTT_lo : gridOK LTT 400 (-468) 809 = true ∧ (1126714453591 / 1000000000000 : ℚ) ≤ gridLo LTT 400 (-468) 809 := by
  have h := (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_0)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_1)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_2)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_3)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_4)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_5)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_6)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_7)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_8)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_9)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_10)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_11)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_12)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_13)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_14)
    (chunkLo_append (by norm_num) (chunkLo_spec cTT_lo_15)
    (chunkLo_spec cTT_lo_16)))))))))))))))))
  exact ⟨h.1, by refine le_trans ?_ h.2; norm_num⟩

set_option maxRecDepth 100000 in
theorem cTT_hi_0 : chunkHi LTT 400 (-469) 50 (1150949477 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_1 : chunkHi LTT 400 (-419) 50 (10171444073 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_2 : chunkHi LTT 400 (-369) 50 (10237191613 / 250000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_3 : chunkHi LTT 400 (-319) 50 (69900336847 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_4 : chunkHi LTT 400 (-269) 50 (21684532357 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_5 : chunkHi LTT 400 (-219) 50 (152309880849 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_6 : chunkHi LTT 400 (-169) 50 (93538941339 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_7 : chunkHi LTT 400 (-119) 50 (96035071249 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_8 : chunkHi LTT 400 (-69) 50 (159135987319 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_9 : chunkHi LTT 400 (-19) 50 (10546130613 / 100000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_10 : chunkHi LTT 400 (31) 50 (1791675907 / 31250000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_11 : chunkHi LTT 400 (81) 50 (26784204857 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_12 : chunkHi LTT 400 (131) 50 (5693341329 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_13 : chunkHi LTT 400 (181) 50 (4587997973 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_14 : chunkHi LTT 400 (231) 50 (344859239 / 200000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_15 : chunkHi LTT 400 (281) 50 (482059647 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTT_hi_16 : chunkHi LTT 400 (331) 11 (12943857 / 1000000000000 : ℚ) = true := by
  decide +kernel

theorem gTT_hi : gridOK LTT 400 (-469) 811 = true ∧ gridHi LTT 400 (-469) 811 ≤ (11437364143 / 10000000000 : ℚ) := by
  have h := (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_0)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_1)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_2)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_3)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_4)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_5)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_6)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_7)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_8)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_9)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_10)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_11)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_12)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_13)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_14)
    (chunkHi_append (by norm_num) (chunkHi_spec cTT_hi_15)
    (chunkHi_spec cTT_hi_16)))))))))))))))))
  exact ⟨h.1, by refine le_trans h.2 ?_; norm_num⟩

set_option maxRecDepth 100000 in
theorem cTRT_lo_0 : chunkLo LTRT 200 (-392) 50 (1800783139 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_1 : chunkLo LTRT 200 (-342) 50 (14525144393 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_2 : chunkLo LTRT 200 (-292) 50 (678532653 / 20000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_3 : chunkLo LTRT 200 (-242) 50 (66995061753 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_4 : chunkLo LTRT 200 (-192) 50 (14823863511 / 125000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_5 : chunkLo LTRT 200 (-142) 50 (92354891167 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_6 : chunkLo LTRT 200 (-92) 50 (235971254087 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_7 : chunkLo LTRT 200 (-42) 50 (222153405337 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_8 : chunkLo LTRT 200 (8) 50 (33424039351 / 250000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_lo_9 : chunkLo LTRT 200 (58) 43 (31908131517 / 1000000000000 : ℚ) = true := by
  decide +kernel

theorem gTRT_lo : gridOK LTRT 200 (-392) 493 = true ∧ (1046078043841 / 1000000000000 : ℚ) ≤ gridLo LTRT 200 (-392) 493 := by
  have h := (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_0)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_1)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_2)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_3)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_4)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_5)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_6)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_7)
    (chunkLo_append (by norm_num) (chunkLo_spec cTRT_lo_8)
    (chunkLo_spec cTRT_lo_9))))))))))
  exact ⟨h.1, by refine le_trans ?_ h.2; norm_num⟩

set_option maxRecDepth 100000 in
theorem cTRT_hi_0 : chunkHi LTRT 200 (-393) 50 (3601786679 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_1 : chunkHi LTRT 200 (-343) 50 (14525682497 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_2 : chunkHi LTRT 200 (-293) 50 (8481895611 / 250000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_3 : chunkHi LTRT 200 (-243) 50 (2093705719 / 31250000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_4 : chunkHi LTRT 200 (-193) 50 (59419712107 / 500000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_5 : chunkHi LTRT 200 (-143) 50 (185764710453 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_6 : chunkHi LTRT 200 (-93) 50 (238371497787 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_7 : chunkHi LTRT 200 (-43) 50 (14095888801 / 62500000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_8 : chunkHi LTRT 200 (7) 50 (138008386011 / 1000000000000 : ℚ) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cTRT_hi_9 : chunkHi LTRT 200 (57) 45 (17572381567 / 500000000000 : ℚ) = true := by
  decide +kernel

theorem gTRT_hi : gridOK LTRT 200 (-393) 495 = true ∧ gridHi LTRT 200 (-393) 495 ≤ (1060716637043 / 1000000000000 : ℚ) := by
  have h := (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_0)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_1)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_2)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_3)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_4)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_5)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_6)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_7)
    (chunkHi_append (by norm_num) (chunkHi_spec cTRT_hi_8)
    (chunkHi_spec cTRT_hi_9))))))))))
  exact ⟨h.1, by refine le_trans h.2 ?_; norm_num⟩

end HairSpec.TiltQ
