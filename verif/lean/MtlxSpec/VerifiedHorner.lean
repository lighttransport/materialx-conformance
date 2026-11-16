import MtlxSpec.VerifiedSinCos

namespace MtlxSpec.VerifiedTrig
open Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def hornerQ : List Rat → Rat → Rat
  | [], _ => 0
  | c::cs, z => c+z*hornerQ cs z

def absoluteBudget : List Rat → Rat → Rat
  | [], _ => 0
  | c::cs, r => |c| + r*absoluteBudget cs r

def derivativeBudget : List Rat → Rat → Rat
  | [], _ => 0
  | _::cs, r => absoluteBudget cs r+r*derivativeBudget cs r

theorem absoluteBudget_nonneg (cs : List Rat) (r : Rat) (hr : 0 ≤ r) :
    0 ≤ absoluteBudget cs r := by
  induction cs with
  | nil => simp [absoluteBudget]
  | cons c cs ih => simp only [absoluteBudget]; positivity

theorem derivativeBudget_nonneg (cs : List Rat) (r : Rat) (hr : 0 ≤ r) :
    0 ≤ derivativeBudget cs r := by
  induction cs with
  | nil => simp [derivativeBudget]
  | cons c cs ih =>
    simp only [derivativeBudget]
    exact add_nonneg (absoluteBudget_nonneg cs r hr) (mul_nonneg hr ih)

theorem hornerQ_abs_le (cs : List Rat) (z r : Rat) (hr : 0 ≤ r) (hz : |z| ≤ r) :
    |hornerQ cs z| ≤ absoluteBudget cs r := by
  induction cs with
  | nil => simp [hornerQ,absoluteBudget]
  | cons c cs ih =>
    calc |hornerQ (c::cs) z| ≤ |c| + |z| * |hornerQ cs z| := by
           simpa [hornerQ,abs_mul] using abs_add_le c (z*hornerQ cs z)
         _ ≤ |c| + r*absoluteBudget cs r := by gcongr

theorem hornerQ_lipschitz (cs : List Rat) (z w r : Rat) (hr : 0 ≤ r)
    (hz : |z| ≤ r) (hw : |w| ≤ r) :
    |hornerQ cs z-hornerQ cs w| ≤ derivativeBudget cs r*|z-w| := by
  induction cs with
  | nil => simp [hornerQ,derivativeBudget]
  | cons c cs ih =>
    have habs := hornerQ_abs_le cs z r hr hz
    calc |hornerQ (c::cs) z-hornerQ (c::cs) w| =
           |(z-w)*hornerQ cs z+w*(hornerQ cs z-hornerQ cs w)| := by simp only [hornerQ]; congr 1; ring
         _ ≤ |z-w| * |hornerQ cs z| + |w| * |hornerQ cs z-hornerQ cs w| := by
           simpa [abs_mul] using abs_add_le ((z-w)*hornerQ cs z) (w*(hornerQ cs z-hornerQ cs w))
         _ ≤ |z-w| * absoluteBudget cs r+r*(derivativeBudget cs r*|z-w|) := by gcongr
         _ = derivativeBudget (c::cs) r*|z-w| := by simp only [derivativeBudget]; ring

theorem sine_polynomial_lipschitz (z w : Rat) (hz : |z| ≤ 13/20) (hw : |w| ≤ 13/20) :
    |hornerQ sineCoefficients z-hornerQ sineCoefficients w| ≤ |z-w| := by
  have h := hornerQ_lipschitz sineCoefficients z w (13/20) (by norm_num) hz hw
  have hb : derivativeBudget sineCoefficients (13/20) ≤ 1 := by
    norm_num [derivativeBudget,absoluteBudget,sineCoefficients]
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg (z-w)))

theorem cosine_polynomial_lipschitz (z w : Rat) (hz : |z| ≤ 13/20) (hw : |w| ≤ 13/20) :
    |hornerQ cosineCoefficients z-hornerQ cosineCoefficients w| ≤ |z-w| := by
  have h := hornerQ_lipschitz cosineCoefficients z w (13/20) (by norm_num) hz hw
  have hb : derivativeBudget cosineCoefficients (13/20) ≤ 1 := by
    norm_num [derivativeBudget,absoluteBudget,cosineCoefficients]
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg (z-w)))

private theorem abs_add_four (a b c d : Rat) :
    |a+b+c+d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a+b) c
  have h3 := abs_add_le (a+b+c) d
  linarith

private theorem value_abs_of_error (a b e : Rat) (h : |a-b| ≤ e) : |a| ≤ |b| + e := by
  have h1 := abs_sub_abs_le_abs_sub a b
  linarith

theorem horner_step (c : Rat) (cs : List Rat) (hcs : cs ≠ []) (z : UInt32) :
    horner (roundedCoefficients (c::cs)) z =
      (Binary32.add (roundRat c).bits (Binary32.mul z (horner (roundedCoefficients cs) z)).bits).bits := by
  cases cs with
  | nil => contradiction
  | cons d ds => rfl

/-- All tail coefficients have magnitude at most 1/2. The result remains finite,
intermediate values stay small, and the full Horner error is bounded by 9 ulps
of absolute scale 2^-24, independently of degree. -/
theorem horner_tail_rounding (cs : List Rat) (z : UInt32)
    (hc : ∀ c ∈ cs, |c| ≤ 1/2) (hzf : exponent z < 255) (hz : |value z| ≤ 13/20) :
    exponent (horner (roundedCoefficients cs) z) < 255 ∧
      |value (horner (roundedCoefficients cs) z)| ≤ 3/2 ∧
      |value (horner (roundedCoefficients cs) z)-hornerQ cs (value z)| ≤ 9*pow2 (-24) := by
  have hu : 0 < pow2 (-24) ∧ pow2 (-24) ≤ 1/1000 := by norm_num [pow2]
  induction cs with
  | nil => norm_num [horner,roundedCoefficients,hornerQ,value,toRat,exponent,magnitude,fraction,sign,pow2,magnitudeRat_zero]
  | cons c cs ih =>
    have hcc : |c| ≤ 1/2 := hc c (by simp)
    have hcsmall : |c| < 2 := by linarith
    have hcf := roundRat_finite_of_small c hcsmall
    have hce := roundRat_small_error c hcsmall
    have hcabs : |value (roundRat c).bits| ≤ 1/2+pow2 (-24) :=
      (value_abs_of_error _ _ _ hce).trans (by linarith)
    by_cases he : cs=[]
    · subst cs
      simpa [horner,roundedCoefficients,hornerQ] using
        And.intro hcf (And.intro (show |value (roundRat c).bits| ≤ 3/2 by linarith)
          (show |value (roundRat c).bits-c| ≤ 9*pow2 (-24) by linarith))
    · obtain ⟨htf,hta,hte⟩ := ih (fun q hq => hc q (by simp [hq]))
      let tail := horner (roundedCoefficients cs) z
      let cb := (roundRat c).bits
      let product := (Binary32.mul z tail).bits
      have hprod : |value z*value tail| ≤ 39/40 := by
        rw [abs_mul]
        have h := mul_le_mul hz hta (abs_nonneg (value tail)) (by norm_num : (0:Rat) ≤ 13/20)
        norm_num at h ⊢
        exact h
      have hpsmall : |value z*value tail| < 2 := by linarith
      have hpf := mul_small_finite z tail hzf htf hpsmall
      have hpe := mul_small_error z tail hzf htf hpsmall
      have hpa : |value product| ≤ 39/40+pow2 (-24) :=
        (value_abs_of_error _ _ _ hpe).trans (by linarith)
      have hsum : |value cb+value product| ≤ 59/40+2*pow2 (-24) := by
        have h := abs_add_le (value cb) (value product)
        linarith
      have hssmall : |value cb+value product| < 2 := by linarith [hu.2]
      have hsf := add_small_finite cb product hcf hpf hssmall
      have hse := add_small_error cb product hcf hpf hssmall
      have hsa : |value (Binary32.add cb product).bits| ≤ 3/2 := by
        have h := value_abs_of_error _ _ _ hse
        linarith [hu.2]
      have hserr : |value (Binary32.add cb product).bits-hornerQ (c::cs) (value z)| ≤ 9*pow2 (-24) := by
        have hs : value (Binary32.add cb product).bits-hornerQ (c::cs) (value z) =
            (value (Binary32.add cb product).bits-(value cb+value product))+
            (value cb-c)+(value product-value z*value tail)+
            value z*(value tail-hornerQ cs (value z)) := by simp only [hornerQ]; ring
        rw [hs]
        have ht := mul_le_mul hz hte (abs_nonneg (value tail-hornerQ cs (value z)))
          (by norm_num : (0:Rat) ≤ 13/20)
        have h := abs_add_four (value (Binary32.add cb product).bits-(value cb+value product))
          (value cb-c) (value product-value z*value tail) (value z*(value tail-hornerQ cs (value z)))
        rw [abs_mul] at h
        linarith
      rw [horner_step c cs he z]
      exact ⟨hsf,hsa,hserr⟩

/-- Leading coefficient may have magnitude one; all remaining coefficients use
 the tail theorem. This covers both sine and cosine schedules. -/
theorem horner_front_rounding (c : Rat) (cs : List Rat) (z : UInt32)
    (hc : |c| ≤ 1) (hcs : ∀ q ∈ cs, |q| ≤ 1/2) (hne : cs ≠ [])
    (hzf : exponent z < 255) (hz : |value z| ≤ 13/20) :
    exponent (horner (roundedCoefficients (c::cs)) z) < 255 ∧
      |value (horner (roundedCoefficients (c::cs)) z)| < 2 ∧
      |value (horner (roundedCoefficients (c::cs)) z)-hornerQ (c::cs) (value z)| ≤ 9*pow2 (-24) := by
  have hu : 0 < pow2 (-24) ∧ pow2 (-24) ≤ 1/1000 := by norm_num [pow2]
  have hcsmall : |c| < 2 := by linarith
  have hcf := roundRat_finite_of_small c hcsmall
  have hce := roundRat_small_error c hcsmall
  have hcabs : |value (roundRat c).bits| ≤ 1+pow2 (-24) :=
    (value_abs_of_error _ _ _ hce).trans (by linarith)
  obtain ⟨htf,hta,hte⟩ := horner_tail_rounding cs z hcs hzf hz
  let tail := horner (roundedCoefficients cs) z
  let cb := (roundRat c).bits
  let product := (Binary32.mul z tail).bits
  have hprod : |value z*value tail| ≤ 39/40 := by
    rw [abs_mul]
    have h := mul_le_mul hz hta (abs_nonneg (value tail)) (by norm_num : (0:Rat) ≤ 13/20)
    norm_num at h ⊢
    exact h
  have hpsmall : |value z*value tail| < 2 := by linarith
  have hpf := mul_small_finite z tail hzf htf hpsmall
  have hpe := mul_small_error z tail hzf htf hpsmall
  have hpa : |value product| ≤ 39/40+pow2 (-24) :=
    (value_abs_of_error _ _ _ hpe).trans (by linarith)
  have hsum : |value cb+value product| ≤ 79/40+2*pow2 (-24) := by
    have h := abs_add_le (value cb) (value product)
    linarith
  have hssmall : |value cb+value product| < 2 := by linarith [hu.2]
  have hsf := add_small_finite cb product hcf hpf hssmall
  have hse := add_small_error cb product hcf hpf hssmall
  have hsa : |value (Binary32.add cb product).bits| < 2 := by
    have h := value_abs_of_error _ _ _ hse
    linarith [hu.2]
  have hserr : |value (Binary32.add cb product).bits-hornerQ (c::cs) (value z)| ≤ 9*pow2 (-24) := by
    have hs : value (Binary32.add cb product).bits-hornerQ (c::cs) (value z) =
        (value (Binary32.add cb product).bits-(value cb+value product))+
        (value cb-c)+(value product-value z*value tail)+
        value z*(value tail-hornerQ cs (value z)) := by simp only [hornerQ]; ring
    rw [hs]
    have ht := mul_le_mul hz hte (abs_nonneg (value tail-hornerQ cs (value z)))
      (by norm_num : (0:Rat) ≤ 13/20)
    have h := abs_add_four (value (Binary32.add cb product).bits-(value cb+value product))
      (value cb-c) (value product-value z*value tail) (value z*(value tail-hornerQ cs (value z)))
    rw [abs_mul] at h
    linarith
  rw [horner_step c cs hne z]
  exact ⟨hsf,hsa,hserr⟩

end MtlxSpec.VerifiedTrig
