import MtlxSpec.SamplingErrorWeight

/-
# Worked example: concrete entering-pair Fresnel chain (compiler-trust, not audited)

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

This module collects the concrete binary32 instantiation at `η = 2/3`, `c = 9/10`: the bit
patterns, the derived quotients, and the resulting absolute/relative Fresnel bounds.  It is
**not** on the critical path of the certified theorem set and it uses `native_decide` for
closed rational computations, which introduces private compiler-trust axioms.  It is
therefore deliberately excluded from the umbrella module `MtlxSpec` and from
`Audit/Axioms.lean`; `lake build` still compiles it, so it stays `sorry`-free.

The audited chain uses the symbolic worst-case lemmas in `MtlxSpec.SamplingGoodDomain`
instead (`errF_good_domain`, `epsG_at_nl_cutoff`), which need no compiler-trust axioms.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport MeasureTheory Set
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Proof-of-concept for the per-cell Fl discharge: for concrete entering-pair bits,
    `mul_Fl` plus decidable finite/underflow side conditions prove the `Fl` fact for the
    `η * ch` product used by `fres_F`.  The general per-cell chain follows this pattern. -/
theorem fresnelEtaMulFl_concrete :
    let eta : MtlxSpec.Binary32.Bits := (MtlxSpec.Binary32.roundRat (2 / 3 : Rat)).bits
    let ch : MtlxSpec.Binary32.Bits := (MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits
    MtlxSpec.LobeError.Fl ((2 : ℝ)⁻¹ ^ 24)
      ((MtlxSpec.Binary32.value eta : ℝ) * (MtlxSpec.Binary32.value ch : ℝ))
      ((MtlxSpec.Binary32.value (MtlxSpec.Binary32.mul eta ch).bits : Rat) : ℝ) := by
  dsimp only
  exact (MtlxSpec.LobeError.mul_Fl
    (MtlxSpec.Binary32.roundRat (2 / 3 : Rat)).bits
    (MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)).2


/-- Concrete incidence and tangent `Rel` hypotheses for `fres_F` at the entering pair
    `η = 2/3`, `c = 9/10` (bits from `roundRat`).  These are the first two hypotheses of
    the per-cell Fresnel instantiation; the remaining `Fl` facts follow the same Rat-level
    `native_decide` pattern. -/
theorem fresnelConcreteIncidence :
    let chQ : Rat := MtlxSpec.Binary32.value
      ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits)
    MtlxSpec.LobeError.Rel ((9 / 10 : Rat) : ℝ) (chQ : ℝ) (1 / 100000 : ℝ) := by
  dsimp only
  have hq : |MtlxSpec.Binary32.value ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits) -
      (9 / 10 : Rat)| ≤ (1 / 100000 : Rat) * (9 / 10 : Rat) := by
    native_decide
  unfold MtlxSpec.LobeError.Rel
  norm_num
  have hqr : (|MtlxSpec.Binary32.value ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits) -
      (9 / 10 : Rat)| : ℝ) ≤ (((1 / 100000 : Rat) * (9 / 10 : Rat) : Rat) : ℝ) := by
    exact_mod_cast hq
  norm_num at hqr ⊢
  exact hqr

/-- Full concrete fres_F instantiation for the entering pair at c=9/10. -/
noncomputable abbrev uu : ℝ := ((2:ℝ)⁻¹^24)
def bb (q : Rat) : Bits := (roundRat q).bits
def etaQ : Rat := 2/3
def chQ : Rat := value (bb (9/10))
def Delta : Rat := 206/225
def thQ : Rat := value (sqrt (bb Delta)).bits
def etaCq : Rat := value (bb (etaQ * chQ))
def numQ : Rat := value (bb (etaCq - thQ))
def denQ : Rat := value (bb (etaCq + thQ))
def rsQ : Rat := value (bb (numQ / denQ))
def etaTq : Rat := value (bb (etaQ * thQ))
def pnQ : Rat := value (bb (chQ - etaTq))
def pdQ : Rat := value (bb (chQ + etaTq))
def rpQ : Rat := value (bb (pnQ / pdQ))
def rs2Q : Rat := value (bb (rsQ * rsQ))
def rp2Q : Rat := value (bb (rpQ * rpQ))
def sumQ : Rat := value (bb (rs2Q + rp2Q))
def eDisc : Rat := |value (bb Delta) - Delta| / Delta
noncomputable def etR : ℝ := (eDisc : ℝ) + uu * (1 + (eDisc : ℝ))
noncomputable def tR : ℝ := Real.sqrt ((Delta : Rat) : ℝ)
noncomputable def thR : ℝ := (thQ : ℝ)
-- all Fl facts (verified previously)
noncomputable def FhR : ℝ := (sumQ/2 : ℝ)
noncomputable def FR : ℝ :=
  ((((etaQ:ℝ) * ((9/10:Rat):ℝ) - tR) / ((etaQ:ℝ) * ((9/10:Rat):ℝ) + tR)) ^ 2 +
    ((((9/10:Rat):ℝ) - (etaQ:ℝ) * tR) / (((9/10:Rat):ℝ) + (etaQ:ℝ) * tR)) ^ 2) / 2
theorem fresnelConcreteBound : |FhR - FR| ≤ MtlxSpec.LobeError.errF MtlxSpec.LobeError.u24 (1/100000) etR (etaQ:ℝ) (5/9) (1/4) := by
  unfold FR
  apply MtlxSpec.LobeError.fres_F (u := MtlxSpec.LobeError.u24) (ec := (1/100000:ℝ)) (et := etR)
    (η := (etaQ:ℝ)) (c := ((9/10:Rat):ℝ)) (t := tR) (ch := (chQ:ℝ)) (th := (thQ:ℝ))
    (κ := (5/9:ℝ)) (cmin := (1/4:ℝ))
    (ηch := (etaCq:ℝ)) (numh := (numQ:ℝ)) (denh := (denQ:ℝ)) (rsh := (rsQ:ℝ))
    (ηth := (etaTq:ℝ)) (pnh := (pnQ:ℝ)) (pdh := (pdQ:ℝ)) (rph := (rpQ:ℝ))
    (rs2h := (rs2Q:ℝ)) (rp2h := (rp2Q:ℝ)) (sumh := (sumQ:ℝ)) (Fh := FhR)
  · exact MtlxSpec.LobeError.u24_nonneg
  · norm_num
  · have he0q : 0 ≤ eDisc := by unfold eDisc Delta; positivity
    have he0r : 0 ≤ (eDisc : ℝ) := by exact_mod_cast he0q
    unfold etR
    have hu := MtlxSpec.LobeError.u24_nonneg
    nlinarith [mul_nonneg hu (by linarith : 0 ≤ 1 + (eDisc:ℝ))]
  · norm_num [etaQ]
  · norm_num
  · norm_num
  · unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  · unfold tR; rw [← sq, Real.sq_sqrt] <;> norm_num [Delta, etaQ]
  · norm_num [etaQ]
  · have hq : (5/9:Rat) ≤ |etaQ*etaQ - 1| := by norm_num [etaQ]
    have hqr : ((5/9:Rat):ℝ) ≤ ((|etaQ*etaQ - 1| : Rat) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_abs, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, etaQ] using hqr
  · norm_num
  · have htpos : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
    norm_num [etaQ]
    nlinarith
  · unfold chQ; exact MtlxSpec.Certified.fresnelConcreteIncidence
  · -- hth
    have hs := MtlxSpec.LobeError.sqrt_Fl (bb Delta) (by native_decide) (by native_decide) (by native_decide)
    have hdisc : MtlxSpec.LobeError.Rel ((Delta : Rat) : ℝ) (value (bb Delta) : ℝ) (eDisc : ℝ) := by
      have hq0 : (0:Rat) ≤ Delta := by norm_num [Delta]
      have hq : |value (bb Delta) - Delta| ≤ eDisc * Delta := by
        unfold eDisc bb
        field_simp
        native_decide
      unfold MtlxSpec.LobeError.Rel
      norm_num
      rw [abs_of_nonneg (by exact_mod_cast hq0 : (0:ℝ) ≤ ((Delta:Rat):ℝ))]
      have hqr : (|value (bb Delta) - Delta| : ℝ) ≤ ((eDisc * Delta : Rat) : ℝ) := by exact_mod_cast hq
      norm_num at hqr ⊢
      exact hqr
    have he0 : 0 ≤ (eDisc : ℝ) := by
      have hq0 : 0 ≤ eDisc := by unfold eDisc Delta; positivity
      exact_mod_cast hq0
    have he1 : (eDisc : ℝ) ≤ 1 := by
      have hq1 : eDisc ≤ 1 := by unfold eDisc Delta bb; native_decide
      exact_mod_cast hq1
    unfold tR etR
    exact MtlxSpec.LobeError.rel_sqrt (by positivity : 0 ≤ MtlxSpec.LobeError.u24) he0 he1 (by norm_num [Delta]) hdisc hs.2
  · unfold etaCq; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaQ*chQ) false (by native_decide) (by native_decide)).2
  · unfold numQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaCq-thQ) false (by native_decide) (by native_decide)).2
  · unfold denQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaCq+thQ) false (by native_decide) (by native_decide)).2
  · unfold rsQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (numQ/denQ) false (by native_decide) (by native_decide)).2
  · unfold etaTq; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaQ*thQ) false (by native_decide) (by native_decide)).2
  · unfold pnQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (chQ-etaTq) false (by native_decide) (by native_decide)).2
  · unfold pdQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (chQ+etaTq) false (by native_decide) (by native_decide)).2
  · unfold rpQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (pnQ/pdQ) false (by native_decide) (by native_decide)).2
  · unfold rs2Q; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rsQ*rsQ) false (by native_decide) (by native_decide)).2
  · unfold rp2Q; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rpQ*rpQ) false (by native_decide) (by native_decide)).2
  · unfold sumQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rs2Q+rp2Q) false (by native_decide) (by native_decide)).2
  · rfl
  · -- hden1: eDen = max(eEtaC(ec), et) + u(1+max(...)) < 1, with et = etR small
    have hEDq : eDisc ≤ (1/1000000:Rat) := by unfold eDisc Delta bb; native_decide
    have hEDr0 : (eDisc : ℝ) ≤ ((1/1000000:Rat):ℝ) := by exact_mod_cast hEDq
    have hEDr : (eDisc : ℝ) ≤ (1/1000000:ℝ) := by simpa using hEDr0
    unfold MtlxSpec.LobeError.eDen etR
    have hu : MtlxSpec.LobeError.u24 = (1/16777216:ℝ) := by norm_num [MtlxSpec.LobeError.u24]
    rw [hu]
    norm_num at hEDr ⊢
    have hcoef : (0:ℝ) ≤ 281475010265089 / 281474976710656 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hEDr hcoef
    norm_num at hmul
    have hbnd : |↑(value (bb Delta)) - ↑(206/225 : Rat)| ≤ 1/1000000 := by
      have hq : |value (bb Delta) - (206/225:Rat)| ≤ (1/1000000:Rat) := by
        unfold bb
        native_decide
      exact_mod_cast hq
    dsimp only [MtlxSpec.LobeError.eEtaC]
    norm_num at hmul ⊢
    have hb : (1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ)*(1+(eDisc:ℝ)) ≤ 2 := by nlinarith
    have hcoef' : (0:ℝ) ≤ 16777217/16777216 := by positivity
    have hmul2 : ((1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ)*(1+(eDisc:ℝ))) * (16777217/16777216:ℝ) ≤ 2 * (16777217/16777216:ℝ) := by
      exact mul_le_mul_of_nonneg_right hb hcoef'
    norm_num at hmul2 ⊢
    have hh1 : max (16877217 / 1677721600000) ((eDisc:ℝ) + 1 / 16777216 * (1 + (eDisc:ℝ))) ≤ 2/100000 := by
      apply max_le
      · norm_num
      · norm_num at hmul ⊢
        nlinarith
    let mx := max (16877217 / 1677721600000) ((eDisc:ℝ) + 1 / 16777216 * (1 + (eDisc:ℝ)))
    change mx + (1 / 16777216) * (1 + mx) < 1
    have hmx : mx ≤ 2/100000 := hh1
    nlinarith
  · -- hpd1, using eDisc <= 1/1000000
    have hEDq : eDisc ≤ (1/1000000:Rat) := by unfold eDisc Delta bb; native_decide
    have hEDr0 : (eDisc : ℝ) ≤ ((1/1000000:Rat):ℝ) := by exact_mod_cast hEDq
    have hEDr : (eDisc : ℝ) ≤ (1/1000000:ℝ) := by simpa using hEDr0
    have hED0q : (0:Rat) ≤ eDisc := by unfold eDisc Delta; positivity
    have hED0 : 0 ≤ (eDisc : ℝ) := by exact_mod_cast hED0q
    unfold MtlxSpec.LobeError.ePd etR
    dsimp only [MtlxSpec.LobeError.eEtaT]
    have hu : MtlxSpec.LobeError.u24 = (1/16777216:ℝ) := by norm_num [MtlxSpec.LobeError.u24]
    rw [hu]
    norm_num at hEDr ⊢
    have hinner : ((1:ℝ) + ((eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)))) * (16777217 / 16777216) - 1 ≤ (1/100000:ℝ) := by
      have hb : (1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)) ≤ 2 := by nlinarith
      have hcoef : (0:ℝ) ≤ 16777217/16777216 := by positivity
      have hmul : ((1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ))) * (16777217/16777216:ℝ) ≤ 2 * (16777217/16777216:ℝ) := by
        exact mul_le_mul_of_nonneg_right hb hcoef
      norm_num at hmul ⊢
      linarith
    have hm : max (1/100000 : ℝ) (((1:ℝ) + ((eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)))) * (16777217 / 16777216) - 1) = 1/100000 := by
      rw [max_eq_left hinner]
    rw [hm]
    norm_num


/-- Concrete numeric bound on errF for the instantiated entering-pair error parameters.
    Proved by norm_num over the fully-unrolled errF chain. -/
theorem eDisc_value : eDisc = (71/3456106496:Rat) := by native_decide

theorem etR_le : etR ≤ (1/100000:ℝ) := by
  rw [etR, eDisc_value]
  norm_num [MtlxSpec.LobeError.u24]

theorem errF_concrete_le :
    MtlxSpec.LobeError.errF MtlxSpec.LobeError.u24 (1 / 100000) etR (etaQ : ℝ) (5 / 9) (1 / 4)
      ≤ 1 / 2000 := by
  rw [etR, eDisc_value]
  unfold MtlxSpec.LobeError.errF MtlxSpec.LobeError.errSum MtlxSpec.LobeError.eRs2
    MtlxSpec.LobeError.eRs MtlxSpec.LobeError.eDen MtlxSpec.LobeError.errRp2
    MtlxSpec.LobeError.errRp MtlxSpec.LobeError.kP MtlxSpec.LobeError.ePd
    MtlxSpec.LobeError.errPn MtlxSpec.LobeError.eEtaT MtlxSpec.LobeError.errNum
    MtlxSpec.LobeError.eEtaC
  norm_num [etaQ, MtlxSpec.LobeError.u24]

/-- The concrete Fresnel absolute-error conclusion for the entering pair: bounded by 1/2000. -/
theorem fresnelConcreteAbsBound : |FhR - FR| ≤ 1 / 2000 :=
  (fresnelConcreteBound).trans errF_concrete_le

/-- Concrete relative Fresnel bound: `Rel FR Fh (1/40)`, composed from the absolute bound
    `fresnelConcreteAbsBound` and the lower bound `F ≥ Fmin = 1/50` (via `fres_ge_F0`). -/
theorem fresnelConcreteRelBound : MtlxSpec.LobeError.Rel FR FhR (1 / 40) := by
  apply fresnelRel_of_abs_bound fresnelConcreteAbsBound
  have hF0 : (((2 / 3 : ℝ) - 1) / ((2 / 3 : ℝ) + 1)) ^ 2 = (1 / 25 : ℝ) := by norm_num
  have htpos : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  have hge := MtlxSpec.LobeError.fres_ge_F0 (η := (2 / 3 : ℝ)) (c := (9 / 10 : ℝ)) (t := tR)
    (by norm_num) (by norm_num) htpos (by norm_num [MtlxSpec.LobeError.kEta])
  rw [hF0] at hge
  have hFR : FR = ((((3 / 5 : ℝ) - tR) / ((3 / 5 : ℝ) + tR)) ^ 2 +
      (((9 / 10 : ℝ) - (2 / 3 : ℝ) * tR) / ((9 / 10 : ℝ) + (2 / 3 : ℝ) * tR)) ^ 2) / 2 := by
    unfold FR etaQ
    norm_num
  rw [hFR]
  norm_num at hge ⊢
  exact le_trans (by norm_num : (1 / 50 : ℝ) ≤ 1 / 25) hge

namespace MtlxSpec.LobeError

open MtlxSpec.Certified

/-- Concrete pointwise sample-weight error bound, from the tighter `errF`-based absolute
    bound (`|FhR - FR| <= 1/2000`).  Kept for continuity with the earlier sharp-Fresnel
    development; the audited chain uses the symbolic `errF_good_domain` instead. -/
theorem pointwiseFresnelAbs : |(sumQ / 2 : ℝ) - FR| ≤ (1 / 1000 : ℝ) :=
  (fresnelConcreteAbsBound).trans (by norm_num)

end MtlxSpec.LobeError

end MtlxSpec.Certified
