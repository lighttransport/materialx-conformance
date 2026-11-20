import MtlxSpec.AlbedoBinary64Eta
import MtlxSpec.AlbedoTableData

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: Installed cert_albedo_eta, in native scan order. -/
def installedEtaSlabs : List (Nat × Rat) :=
  [(0,6004799503160661/2^53), (1,3/2), (2,5/8), (3,3602879701896397/2^51)]

/-- SPEC: Installed CERT_ALBEDO_ETA_HALFWIDTH, exact binary64 dyadic. -/
def installedEtaHalfwidth : Rat := 5764607523034235/2^59

/-- The executable slab model is the generated header data, not an independent
set of decimal approximations. -/
theorem installedEtaSlabs_data : installedEtaSlabs =
    AlbedoTableData.etaCentres.mapIdx (fun i p => (i,(p.1 : Rat)/2^p.2)) := by
  norm_num [installedEtaSlabs,AlbedoTableData.etaCentres,List.mapIdx,List.mapIdx.go]

theorem installedEtaHalfwidth_data : installedEtaHalfwidth =
    (AlbedoTableData.halfwidthNum : Rat)/2^AlbedoTableData.halfwidthExp := by
  decide +kernel

theorem installedEtaSlabs_range (p : Nat × Rat) (hp : p ∈ installedEtaSlabs) :
    p.1 < 4 ∧ 0 < p.2 ∧ p.2 < 2 := by
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h <;> subst p <;> norm_num

/-- Installed selected-slab acceptance implies exact rational slab coverage
up to the derived binary64 test budget, for eta in [0,2]. -/
theorem installedEta_selection_sound (eta : Rat) (h0 : 0 ≤ eta) (h2 : eta ≤ 2)
    (p : Nat × Rat) (h : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) :
    p.1 < 4 ∧ |eta-p.2| ≤ installedEtaHalfwidth-lookupEpsilon+(1 : Rat)/2^45 := by
  have hs := selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p h
  have hr := installedEtaSlabs_range p hs.1
  refine ⟨hr.1, binary64EtaAccept_sound eta p.2 installedEtaHalfwidth ?_ ?_ hs.2⟩
  · rw [abs_lt]; constructor <;> linarith [hr.2.1,hr.2.2]
  · norm_num [installedEtaHalfwidth,lookupEpsilon]

/-- SPEC: Installed eta centre lookup by table index. -/
def installedEtaCentre (e : Nat) : Rat := (installedEtaSlabs.getD e (0,0)).2

theorem installedEtaSlabs_centre (p : Nat × Rat) (hp : p ∈ installedEtaSlabs) :
    p.2 = installedEtaCentre p.1 := by
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h <;> subst p <;>
    norm_num [installedEtaCentre,installedEtaSlabs]

/-- At exact promoted eta, epsilon absorbs the derived rounding error. -/
theorem installedEta_selection_cell (eta : Rat) (h0 : 0 ≤ eta) (h2 : eta ≤ 2)
    (p : Nat × Rat) (h : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) :
    p.1 < 4 ∧ |eta-installedEtaCentre p.1| ≤ installedEtaHalfwidth := by
  have hs := installedEta_selection_sound eta h0 h2 p h
  have hc := installedEtaSlabs_centre p (selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p h).1
  have he : (1 : Rat)/2^45 ≤ lookupEpsilon := by norm_num [lookupEpsilon]
  rw [hc] at hs
  exact ⟨hs.1,by linarith [hs.2]⟩

theorem installedEtaSlabs_margin (p : Nat × Rat) (hp : p ∈ installedEtaSlabs) :
    1/2 ≤ p.2 ∧ p.2 ≤ 7/4 := by
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h <;> subst p <;> norm_num

/-- Global rejection proof: nearest rounding cannot turn a difference at least
1/4 into a value accepted by the narrow installed slab threshold. -/
theorem installedEta_large_difference_reject (eta centre : Rat)
    (hd : (1 : Rat)/4 ≤ |eta-centre|) :
    binary64EtaAccept eta centre installedEtaHalfwidth = false := by
  have hquarter : Binary64.magnitudeRat 4598175219545276416 = (1 : Rat)/4 := by
    norm_num [Binary64.magnitudeRat,Binary64.fractionSize,Binary64.pow2]
  have hr := Binary64.nearestMagnitude_ge_representable |eta-centre|
    (abs_nonneg _) 4598175219545276416 (by norm_num [Binary64.maxFinite]) (by simpa [hquarter] using hd)
  rw [hquarter,← Binary64.abs_roundedValue] at hr
  have ht := Binary64.roundedValue_small_error (installedEtaHalfwidth-lookupEpsilon)
    (by norm_num [installedEtaHalfwidth,lookupEpsilon])
  have hthi := (abs_le.mp ht).2
  have hthreshold : Binary64.roundedValue (installedEtaHalfwidth-lookupEpsilon) < (1 : Rat)/4 := by
    norm_num [installedEtaHalfwidth,lookupEpsilon,Binary64.pow2] at hthi ⊢
    linarith
  have hnot : ¬ |Binary64.roundedValue (eta-centre)| ≤
      Binary64.roundedValue (installedEtaHalfwidth-lookupEpsilon) := by linarith
  simp [binary64EtaAccept,hnot]

/-- Any accepted installed slab forces eta into the range required by the
local error proof, even if the caller supplied an arbitrary finite rational. -/
theorem installedEta_selected_range (eta : Rat) (p : Nat × Rat)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) :
    0 ≤ eta ∧ eta ≤ 2 := by
  have hp := selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p hs
  have hc := installedEtaSlabs_margin p hp.1
  constructor
  · by_contra h
    have hd : (1 : Rat)/4 ≤ |eta-p.2| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hf := installedEta_large_difference_reject eta p.2 hd
    rw [hp.2] at hf
    contradiction
  · by_contra h
    have hd : (1 : Rat)/4 ≤ |eta-p.2| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hf := installedEta_large_difference_reject eta p.2 hd
    rw [hp.2] at hf
    contradiction

theorem installedEta_selection_cell_global (eta : Rat) (p : Nat × Rat)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) :
    p.1 < 4 ∧ |eta-installedEtaCentre p.1| ≤ installedEtaHalfwidth := by
  have hr := installedEta_selected_range eta p hs
  exact installedEta_selection_cell eta hr.1 hr.2 p hs

end MtlxSpec.AlbedoTableLookup
