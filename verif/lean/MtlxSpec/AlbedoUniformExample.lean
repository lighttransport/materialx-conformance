import MtlxSpec.AlbedoUniformCell

/-! A concrete kernel-checked nonzero-width parameter/UV certificate.
This is one small UV rectangle, not an installed-cell integral certificate.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def uniformExampleParams (k : Fin 3) : Enclosure :=
  if k.val < 2 then ⟨0x3f000000,0x3f000010⟩ else ⟨0x3fc00000,0x3fc00008⟩

def uniformExampleRangeCheck : Bool :=
  match certifyUniformAlbedoRange uniformExampleParams
      (1/6) (1/6+1/65536) (1/4) (1/4+1/65536) with
  | none => false
  | some r => decide (value r.upper ≤ 1/2)

theorem uniformExampleRangeCheck_true : uniformExampleRangeCheck = true := by
  decide +kernel

theorem uniformExample_positive_width :
    ∀ k : Fin 3, value (uniformExampleParams k).lower < value (uniformExampleParams k).upper := by
  decide +kernel

/-- A numerical acceptance proof, combined with uniform producer soundness,
gives a physical bound for every parameter and UV point in these intervals. -/
theorem uniformExampleResponse_upper (mu alpha eta u v : ℝ)
    (hm : (uniformExampleParams 0).Contains mu)
    (ha : (uniformExampleParams 1).Contains alpha)
    (he : (uniformExampleParams 2).Contains eta)
    (hu : (1/6:ℝ) ≤ u ∧ u ≤ (1/6+1/65536:ℝ))
    (hv : (1/4:ℝ) ≤ v ∧ v ≤ (1/4+1/65536:ℝ)) :
    uniformAlbedoResponse mu alpha eta u v ≤ 1/2 := by
  have ht := uniformExampleRangeCheck_true
  unfold uniformExampleRangeCheck at ht
  cases hr : certifyUniformAlbedoRange uniformExampleParams
      (1/6) (1/6+1/65536) (1/4) (1/4+1/65536) with
  | none => simp only [hr,Bool.false_eq_true] at ht
  | some r =>
    rw [hr] at ht
    have hb : value r.upper ≤ 1/2 := of_decide_eq_true ht
    have hs := certifyUniformAlbedoRange_sound uniformExampleParams
      (1/6) (1/6+1/65536) (1/4) (1/4+1/65536) r hr mu alpha eta u v hm ha he
      (by simpa using hu) (by simpa using hv)
    have hbr : (value r.upper : ℝ) ≤ ((1/2 : Rat) : ℝ) := (Rat.cast_le (K := ℝ)).mpr hb
    exact hs.2.2.trans (by norm_num at hbr ⊢; exact hbr)

end MtlxSpec.Certified
