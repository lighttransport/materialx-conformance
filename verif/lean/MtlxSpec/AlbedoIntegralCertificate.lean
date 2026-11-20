import MtlxSpec.UvIntegralPartition

namespace MtlxSpec.Certified
open MeasureTheory

/-- SPEC: Conservative albedo table: a proposed partition must check over the
whole unit square and its integral upper endpoint must fit the emitted entry.
Leaf arithmetic and its physical-integrand correspondence are separate duties. -/
def checkAlbedoIntegral (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (tree : UvPartition) (upper : Rat) : Bool :=
  match checkUvIntegralPartition leaf tree 0 1 0 1 with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

/-- Partition acceptance yields a physical integral bound only with a proved
leaf checker and a proved identification of that integral with the albedo. -/
theorem checkAlbedoIntegral_sound
    (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hleaf : ∀ a b c d r, leaf a b c d = some r →
      RectangleRangeContains f a b c d r.range ∧
      r.integral.Contains (uvRectangleIntegral (fun u v => f (u,v)) a b c d))
    (tree : UvPartition) (upper : Rat) (E : ℝ)
    (hE : E = uvRectangleIntegral (fun u v => f (u,v)) 0 1 0 1)
    (h : checkAlbedoIntegral leaf tree upper = true) : E ≤ (upper : ℝ) := by
  unfold checkAlbedoIntegral at h
  cases hc : checkUvIntegralPartition leaf tree 0 1 0 1 with
  | none => simp [hc] at h
  | some out =>
    rw [hc] at h
    have hb : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    have hs := checkUvIntegralPartition_sound leaf f hf hleaf tree 0 1 0 1 out hc
    rw [hE]
    simpa using hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).2 hb.1)

/-- Missing partitions reject; no default numerical upper bound is certified. -/
theorem checkAlbedoIntegral_reject
    (leaf : Rat → Rat → Rat → Rat → Option UvPartitionBounds)
    (tree : UvPartition) (upper : Rat)
    (h : checkUvIntegralPartition leaf tree 0 1 0 1 = none) :
    checkAlbedoIntegral leaf tree upper = false := by simp [checkAlbedoIntegral,h]

end MtlxSpec.Certified
