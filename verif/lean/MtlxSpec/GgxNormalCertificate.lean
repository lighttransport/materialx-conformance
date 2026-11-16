import MtlxSpec.GgxNormalIntegral
import MtlxSpec.IntervalProgram

/-!
# Exact-rational partition certificates for normal-view GGX
The supplied endpoints form consecutive cells from zero to one. No quadrature
sample is trusted: each cell uses its sound interval expression enclosure or
the analytic unresolved-cell bound. Exact rational summation introduces no
floating accumulation error. The final width gate is exactly 1/5000.
-/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

 theorem program_cell_integral (e : Expr) (box : Nat → Enclosure)
    (env : Nat → ℝ → ℝ) (a b : ℝ) (out : Enclosure)
    (hab : a ≤ b) (he : e.programRange box=some out)
    (hbox : ∀ t ∈ Icc a b, ∀ n, (box n).Contains (env n t))
    (hf : IntervalIntegrable (fun t => e.real (fun n => env n t)) volume a b) :
    (b-a)*(value out.lower:ℝ) ≤ (∫ t in a..b, e.real (fun n => env n t)) ∧
    (∫ t in a..b, e.real (fun n => env n t)) ≤ (b-a)*(value out.upper:ℝ) := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) := e.programRange_sound box (fun n => env n t) (hbox t ht) out he
  constructor
  · have h := integral_mono_on hab (intervalIntegrable_const (c := (value out.lower:ℝ))) hf
      (fun t ht => (hp t ht).2.1)
    simpa using h
  · have h := integral_mono_on hab hf (intervalIntegrable_const (c := (value out.upper:ℝ)))
      (fun t ht => (hp t ht).2.2)
    simpa using h


structure IntegralBounds where
  lower : Rat
  upper : Rat
  deriving Repr, DecidableEq

def IntegralBounds.add (a b : IntegralBounds) : IntegralBounds :=
  ⟨a.lower+b.lower,a.upper+b.upper⟩

def IntegralBounds.Contains (b : IntegralBounds) (x : ℝ) : Prop :=
  (b.lower:ℝ) ≤ x ∧ x ≤ (b.upper:ℝ)

theorem IntegralBounds.add_sound (a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [IntegralBounds.Contains,IntegralBounds.add,Rat.cast_add] at *
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

def normalCellBox (alpha eta a b : Bits) : Nat → Enclosure :=
  fun n => if n=0 then ⟨a,b⟩ else if n=1 then ⟨alpha,alpha⟩ else ⟨eta,eta⟩

def normalCellBounds (alpha eta a b : Bits) : IntegralBounds :=
  let mass := (value b)^2-(value a)^2
  match normalJointDensityExpr.programRange (normalCellBox alpha eta a b) with
  | none => ⟨0,mass⟩
  | some out =>
    ⟨max 0 ((value b-value a)*value out.lower),
     min mass ((value b-value a)*value out.upper)⟩

theorem normalCellBounds_sound (alpha eta a b : Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (hfA : exponent a < 255) (hfB : exponent b < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (ha0 : 0 ≤ value a) (hab : value a ≤ value b) (hb1 : value b ≤ 1) :
    (normalCellBounds alpha eta a b).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ) < (value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ) ≤ 1 := by exact_mod_cast ha1
  have her : (0:ℝ) ≤ (value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ) ≤ (value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ) ≤ (value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ) ≤ 1 := by exact_mod_cast hb1
  have fallback := normalDensity_fallback (value alpha) (value eta) (value a) (value b)
    har ha1r her habr ha0r hb1r
  unfold normalCellBounds
  cases hout : normalJointDensityExpr.programRange (normalCellBox alpha eta a b) with
  | none => simpa [IntegralBounds.Contains,hout] using fallback
  | some out =>
    simp only [hout]
    let env : Nat → ℝ → ℝ := fun n t => if n=0 then t else if n=1 then value alpha else value eta
    have hbox : ∀ t ∈ Icc (value a:ℝ) (value b:ℝ), ∀ n,
        (normalCellBox alpha eta a b n).Contains (env n t) := by
      intro t ht n
      unfold normalCellBox env
      split_ifs <;> simp_all [Enclosure.Contains,Enclosure.Finite]
    have hi := program_cell_integral normalJointDensityExpr (normalCellBox alpha eta a b)
      env (value a) (value b) out habr hout hbox
      (by simpa [normalJointDensityExpr_real,env] using
        (normalDensity_integrable (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r))
    simp only [normalJointDensityExpr_real,env,ite_true,Nat.reduceEqDiff,ite_false] at hi
    simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
    exact ⟨max_le fallback.1 hi.1,le_min fallback.2 hi.2⟩

def normalPartitionBounds (alpha eta start : Bits) : List Bits → Option IntegralBounds
  | [] => if exponent start < 255 ∧ value start=1 then some ⟨0,0⟩ else none
  | stop::rest =>
    if exponent start < 255 ∧ exponent stop < 255 ∧ 0 ≤ value start ∧
        value start ≤ value stop ∧ value stop ≤ 1 then do
      let tail ← normalPartitionBounds alpha eta stop rest
      pure ((normalCellBounds alpha eta start stop).add tail)
    else none

theorem normalPartitionBounds_sound (alpha eta start : Bits) (stops : List Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (out : IntegralBounds) (hc : normalPartitionBounds alpha eta start stops=some out) :
    out.Contains (∫ t in (value start:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) := by
  induction stops generalizing start out with
  | nil =>
    simp only [normalPartitionBounds] at hc
    split_ifs at hc with hs
    · cases Option.some.inj hc
      have hs1 : (value start:ℝ)=1 := by exact_mod_cast hs.2
      simp [IntegralBounds.Contains,hs1]
  | cons stop rest ih =>
    simp only [normalPartitionBounds] at hc
    split_ifs at hc with hs
    · obtain ⟨tail,ht,hout⟩ := bindSome_exists _ _ _ hc
      have heq : (normalCellBounds alpha eta start stop).add tail=out := Option.some.inj hout
      subst out
      have hcell := normalCellBounds_sound alpha eta start stop hfAlpha hfEta hs.1 hs.2.1
        ha ha1 he hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
      have htail := ih stop tail ht
      have har : (0:ℝ) < (value alpha:ℝ) := by exact_mod_cast ha
      have ha1r : (value alpha:ℝ) ≤ 1 := by exact_mod_cast ha1
      have her : (0:ℝ) ≤ (value eta:ℝ) := by exact_mod_cast he
      have ha0r : (0:ℝ) ≤ (value start:ℝ) := by exact_mod_cast hs.2.2.1
      have habr : (value start:ℝ) ≤ (value stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1r : (value stop:ℝ) ≤ 1 := by exact_mod_cast hs.2.2.2.2
      have hsum := IntegralBounds.add_sound _ _ _ _ hcell htail
      rw [integral_add_adjacent_intervals
        (normalDensity_integrable _ _ _ _ har ha1r her habr ha0r hb1r)
        (normalDensity_integrable _ _ _ _ har ha1r her hb1r (le_trans ha0r habr) le_rfl)] at hsum
      exact hsum

theorem IntegralBounds.add_assoc (a b c : IntegralBounds) : (a.add b).add c=a.add (b.add c) := by
  cases a; cases b; cases c
  simp [IntegralBounds.add,_root_.add_assoc]

def normalPartitionAcc (alpha eta start : Bits) : List Bits → IntegralBounds → Option IntegralBounds
  | [],acc => if exponent start < 255 ∧ value start=1 then some acc else none
  | stop::rest,acc =>
    if exponent start < 255 ∧ exponent stop < 255 ∧ 0 ≤ value start ∧
        value start ≤ value stop ∧ value stop ≤ 1 then
      normalPartitionAcc alpha eta stop rest (acc.add (normalCellBounds alpha eta start stop))
    else none

theorem normalPartitionAcc_eq (alpha eta start : Bits) (stops : List Bits) (acc : IntegralBounds) :
    normalPartitionAcc alpha eta start stops acc=
      (normalPartitionBounds alpha eta start stops).map (fun b => acc.add b) := by
  induction stops generalizing start acc with
  | nil =>
    simp only [normalPartitionAcc,normalPartitionBounds]
    split_ifs <;> simp [IntegralBounds.add]
  | cons stop rest ih =>
    simp only [normalPartitionAcc,normalPartitionBounds]
    split_ifs with hs
    · rw [ih]
      cases ht : normalPartitionBounds alpha eta stop rest <;>
        simp [IntegralBounds.add_assoc]
    · rfl

def normalPartitionTail (alpha eta start : Bits) (stops : List Bits) : Option IntegralBounds :=
  normalPartitionAcc alpha eta start stops ⟨0,0⟩

theorem normalPartitionTail_eq (alpha eta start : Bits) (stops : List Bits) :
    normalPartitionTail alpha eta start stops=normalPartitionBounds alpha eta start stops := by
  rw [normalPartitionTail,normalPartitionAcc_eq]
  cases h : normalPartitionBounds alpha eta start stops <;> simp [IntegralBounds.add]

/-- Width is checked on the exact rational sum, not rounded floating endpoints. -/
def normalAlbedoCertificate (alpha eta : Bits) (stops : List Bits) : Option IntegralBounds := do
  if exponent alpha < 255 ∧ exponent eta < 255 ∧ 0 < value alpha ∧ value alpha ≤ 1 ∧ 0 ≤ value eta then
    let out ← normalPartitionTail alpha eta 0 stops
    if out.upper-out.lower ≤ 1/5000 then some out else none
  else none

theorem normalAlbedoCertificate_sound (alpha eta : Bits) (stops : List Bits)
    (out : IntegralBounds) (hc : normalAlbedoCertificate alpha eta stops=some out) :
    out.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    (out.upper:ℝ)-(out.lower:ℝ) ≤ (1:ℝ)/5000 := by
  unfold normalAlbedoCertificate at hc
  simp only [normalPartitionTail_eq] at hc
  split_ifs at hc with hp
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      have hs := normalPartitionBounds_sound alpha eta 0 stops hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 out hb
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      refine ⟨by simpa [hz] using hs,?_⟩
      have hwReal : ((out.upper-out.lower:Rat):ℝ) ≤ ((1/5000:Rat):ℝ) := by exact_mod_cast hw
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hwReal

end MtlxSpec.Certified
