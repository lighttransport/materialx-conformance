import MtlxSpec.Extension.CapSliverCert
import MtlxSpec.Extension.SliverIdeal

/-!
EXT-SUPPORT: EXT-001 — point incidence enclosures for monotone-corner bounds.

At a rational UV point the ideal half-cell certifier uses degenerate intervals,
so it provides a much tighter incidence enclosure than a rectangle jet. This
module exposes that enclosure and proves the containment needed to combine
corner values with a monotonicity certificate.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The real-only incidence enclosure contains the physical incidence. -/
theorem certifySliverOhBoxReal_contains (t : Rat) (ax ay : Bits) (view : BitVec3)
    (a b c d : Rat) (out : SliverOhBoxCertificate)
    (h : certifySliverOhBoxReal t ax ay view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    out.oh.Contains (dot view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v)) := by
  unfold certifySliverOhBoxReal at h
  obtain ⟨half, hhalf, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vx, hvx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vy, hvy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vz, hvz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ex, hex, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ey, hey, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ez, hez, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨e1, he1, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨e2, he2, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hbx := certifyIdealVndfHalfCellReal_sound ax ay view a b c d half hhalf u v hu hv
  have hvxs := rangePoint_sound view.x vx hvx
  have hvys := rangePoint_sound view.y vy hvy
  have hvzs := rangePoint_sound view.z vz hvz
  let hw := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  have hexs := rangeMul_sound vx (idealHalfCellBox half.half 0) ex
    (value view.x : ℝ) (hw 0) hvxs.2 (hbx 0) hex
  have heys := rangeMul_sound vy (idealHalfCellBox half.half 1) ey
    (value view.y : ℝ) (hw 1) hvys.2 (hbx 1) hey
  have hezs := rangeMul_sound vz (idealHalfCellBox half.half 2) ez
    (value view.z : ℝ) (hw 2) hvzs.2 (hbx 2) hez
  have he1s := rangeAdd_sound ex ey e1 _ _ hexs heys he1
  have he2s := rangeAdd_sound e1 ez e2 _ _ he1s hezs he2
  have hsum : e2.Contains ((value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 +
      (value view.z : ℝ) * hw 2) := he2s
  have hdot : dot view.realVector hw =
      (value view.x : ℝ) * hw 0 + (value view.y : ℝ) * hw 1 + (value view.z : ℝ) * hw 2 := by
    simp [dot, BitVec3.realVector, add_assoc]
  exact hdot ▸ hsum

/-- Incidence enclosure at one rational UV point. -/
def capIncidencePoint (u v : Rat) : Option (Rat × Rat) :=
  if 0 < v ∧ v < 1 then
    match capSliverBox u u v v with
    | none => none
    | some cert => some (value cert.oh.lower, value cert.oh.upper)
  else none

theorem capIncidencePoint_sound (u v : Rat) (rng : Rat × Rat)
    (h : capIncidencePoint u v = some rng) :
    (rng.1 : ℝ) ≤ dot capSliverView.realVector
      (anisotropicCapHalf (value capSliverAlpha) (value capSliverAlpha)
        capSliverView.realVector u v) ∧
      dot capSliverView.realVector
        (anisotropicCapHalf (value capSliverAlpha) (value capSliverAlpha)
          capSliverView.realVector u v) ≤ (rng.2 : ℝ) := by
  unfold capIncidencePoint at h
  split_ifs at h with hv
  · cases hc : capSliverBox u u v v with
    | none => simp [hc] at h
    | some cert =>
        simp only [hc] at h
        cases Option.some.inj h
        have hreal : certifySliverOhBoxReal capSliverRho capSliverAlpha capSliverAlpha
            capSliverView u u v v = some cert := by
          rw [← capSliverBox_eq u u v v, hc]
        have hs := certifySliverOhBoxReal_contains capSliverRho capSliverAlpha capSliverAlpha
          capSliverView u u v v cert hreal u v
          (by exact_mod_cast (show (u : ℝ) ≤ u ∧ u ≤ (u : ℝ) from ⟨le_rfl, le_rfl⟩))
          (by exact_mod_cast (show (v : ℝ) ≤ v ∧ v ≤ (v : ℝ) from ⟨le_rfl, le_rfl⟩))
        exact ⟨hs.2.1, hs.2.2⟩

end MtlxSpec.Certified
