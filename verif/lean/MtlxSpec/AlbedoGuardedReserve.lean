import MtlxSpec.AlbedoNativeReserveBudget
import MtlxSpec.AlbedoExecutableLookup
import MtlxSpec.CheckedTransmissionRoundoff
import MtlxSpec.AlbedoReflectionNative
import MtlxSpec.Uniform24Encoding

namespace MtlxSpec.AlbedoTableCert
open AlbedoTableLookup Binary32 MeasureTheory

/-- Binary32 near-match comparison in LightRT's rough evaluator and sampler.
Absolute value is applied after the rounded subtraction. -/
def nativeNearMatchedEta (eta : Bits) : Prop :=
  |value (sub eta 0x3f800000).bits| ≤ value (0x38d1b717 : Bits)

/-- Exactly the binary32 ratios in this closed encoding interval skip the
rough PDF and certificate scale under the native near-match comparison. -/
theorem nativeNearMatchedEta_iff (eta : Bits) (hf : exponent eta < 255)
    (hs : sign eta = false) :
    nativeNearMatchedEta eta ↔ 0x3f7ff973 ≤ magnitude eta ∧ magnitude eta ≤ 0x3f800346 := by
  have he : value eta = magnitudeRat (magnitude eta) := by
    simp [finite_value_sign eta hf, hs]
  have h0 : 0 ≤ value eta := by rw [he]; exact magnitudeRat_nonneg _
  have hmax := finite_abs_bound eta hf
  rw [abs_of_nonneg h0] at hmax
  have hone : value (0x3f800000 : Bits) = 1 := by decide +kernel
  have honeFin : exponent (0x3f800000 : Bits) < 255 := by decide +kernel
  have ht : value (0x38d1b717 : Bits) = 13743895 / 137438953472 := by decide +kernel
  have hmax1 : (1 : Rat) ≤ magnitudeRat maxFinite := by decide +kernel
  have hpow : (0 : Rat) < pow2 103 := by decide +kernel
  have hfinite : |value eta - value (0x3f800000 : Bits)| <
      magnitudeRat maxFinite + pow2 103 := by
    rw [hone, abs_lt]
    constructor <;> linarith
  have herr := (sub_global_error eta (0x3f800000 : Bits) hf honeFin hfinite).2
  rw [hone] at herr
  let delta := value eta - 1
  let rounded := value (sub eta 0x3f800000).bits
  change |rounded - delta| ≤ pow2 (-24) * |delta| + pow2 (-150) at herr
  have hupper : |rounded| ≤ |rounded - delta| + |delta| := by
    simpa only [sub_zero] using abs_sub_le rounded delta (0 : Rat)
  have hlower : |delta| ≤ |rounded - delta| + |rounded| := by
    simpa only [sub_zero, abs_sub_comm delta rounded] using abs_sub_le delta rounded (0 : Rat)
  have hL : magnitudeRat 0x3f7ff973 = 1 - 1677 / 16777216 := by decide +kernel
  have hU : magnitudeRat 0x3f800346 = 1 + 419 / 4194304 := by decide +kernel
  have hLprev : magnitudeRat 0x3f7ff972 = 1 - 839 / 8388608 := by decide +kernel
  have hUnext : magnitudeRat 0x3f800347 = 1 + 839 / 8388608 := by decide +kernel
  have inside : (0x3f7ff973 ≤ magnitude eta ∧ magnitude eta ≤ 0x3f800346) →
      |delta| ≤ 1677 / 16777216 := by
    rintro ⟨hl, hu⟩
    have hlo := magnitudeRat_strictMono.monotone hl
    have hhi := magnitudeRat_strictMono.monotone hu
    rw [hL, ← he] at hlo
    rw [hU, ← he] at hhi
    dsimp only [delta]
    rw [abs_le]
    constructor <;> linarith
  have outside : ¬ (0x3f7ff973 ≤ magnitude eta ∧ magnitude eta ≤ 0x3f800346) →
      839 / 8388608 ≤ |delta| := by
    intro h
    by_cases hlo : 0x3f7ff973 ≤ magnitude eta
    · have hb : 0x3f800347 ≤ magnitude eta := by
        have := fun hu => h ⟨hlo, hu⟩
        omega
      have hb' := magnitudeRat_strictMono.monotone hb
      rw [hUnext, ← he] at hb'
      exact (show 839 / 8388608 ≤ delta by dsimp [delta]; linarith).trans (le_abs_self _)
    · have hb : magnitude eta ≤ 0x3f7ff972 := by omega
      have hb' := magnitudeRat_strictMono.monotone hb
      rw [hLprev, ← he] at hb'
      exact (show 839 / 8388608 ≤ -delta by dsimp [delta]; linarith).trans (neg_le_abs _)
  change |rounded| ≤ value (0x38d1b717 : Bits) ↔ _
  rw [ht]
  norm_num [pow2] at herr
  constructor
  · intro h
    by_contra hn
    linarith only [outside hn, hlower, herr, h]
  · intro h
    linarith only [inside h, hupper, herr]

/-- Exact decoded bounds for the native near-match dispatch interval. -/
theorem nativeNearMatchedEta_value_iff (eta : Bits) (hf : exponent eta < 255)
    (hs : sign eta = false) :
    nativeNearMatchedEta eta ↔
      1 - 1677 / 16777216 ≤ value eta ∧ value eta ≤ 1 + 419 / 4194304 := by
  have hlo : magnitudeRat 0x3f7ff973 = 1 - 1677 / 16777216 := by decide +kernel
  have hhi : magnitudeRat 0x3f800346 = 1 + 419 / 4194304 := by decide +kernel
  have he : value eta = magnitudeRat (magnitude eta) := by
    simp [finite_value_sign eta hf, hs]
  rw [nativeNearMatchedEta_iff eta hf hs, ← hlo, ← hhi, he]
  simp only [magnitudeRat_strictMono.le_iff_le]

/-- The admitted binary32 IOR ratio differs from one by at most 1/10000. -/
theorem nativeNearMatchedEta_error (eta : Bits) (hf : exponent eta < 255)
    (hs : sign eta = false) (h : nativeNearMatchedEta eta) :
    |((value eta : Rat) : ℝ) - 1| ≤ 1/10000 := by
  obtain ⟨hl, hu⟩ := (nativeNearMatchedEta_value_iff eta hf hs).1 h
  have hL := (Rat.cast_le (K := ℝ)).2 hl
  have hU := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hL hU
  rw [abs_le]
  constructor <;> linarith

/-- Incidence at or above 1/32 gives a uniform positive discriminant
margin throughout the near-match dispatch interval. -/
theorem nativeNearMatchedEta_discriminant_margin (eta : Bits)
    (hf : exponent eta < 255) (hs : sign eta = false) (h : nativeNearMatchedEta eta)
    (c : ℝ) (hc : 1/32 ≤ c) (hc1 : c ≤ 1) :
    (1 : ℝ)/2048 ≤ Certified.snellDiscriminant (value eta) c := by
  let e : ℝ := value eta
  obtain ⟨hl, hu⟩ := abs_le.mp (nativeNearMatchedEta_error eta hf hs h)
  change -(1/10000 : ℝ) ≤ e - 1 at hl
  change e - 1 ≤ (1/10000 : ℝ) at hu
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 10001/10000 := by linarith
  have hsq := pow_le_pow_left₀ he0 he1 2
  have hc0 : 0 ≤ c := by linarith
  have hcos := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/32) hc 2
  have hcos1 := pow_le_pow_left₀ hc0 hc1 2
  have hp := mul_le_mul hsq (show 1-c^2 ≤ 1-(1/32 : ℝ)^2 by linarith)
    (sub_nonneg.mpr (by simpa only [one_pow] using hcos1))
    (sq_nonneg (10001/10000 : ℝ))
  change (1 : ℝ)/2048 ≤ 1-e^2*(1-c^2)
  linarith

/-- A checked near-match discriminant retains at least half of the ideal
margin when incidence preparation and rounded evaluation fit the budget. -/
theorem nativeNearMatchedEta_checked_discriminant_margin (eta : Bits)
    (hf : exponent eta < 255) (hs : sign eta = false) (h : nativeNearMatchedEta eta)
    (half view : Certified.BitVec3) (out : Certified.SnellRoundoffCertificate)
    (hcheck : Certified.certifySnellRoundoff half view eta = some out)
    (ideal : Transport.Vec) (e : ℝ)
    (hv : ∀ k, |view.realVector k| ≤ 1)
    (he : ∀ k, |half.realVector k-ideal k| ≤ e)
    (hc : 1/32 ≤ Transport.dot view.realVector ideal)
    (hc1 : Transport.dot view.realVector ideal ≤ 1)
    (hbudget : (Certified.enclosureWidthQ out.discriminant : ℝ) +
      2*(value eta : ℝ)^2*((Certified.enclosureWidthQ out.incidence : ℝ)+3*e) ≤ 1/4096) :
    (1 : ℝ)/4096 ≤ (value (Certified.snellDiscriminantF32 half view eta) : ℝ) := by
  have hi := nativeNearMatchedEta_discriminant_margin eta hf hs h _ hc hc1
  have heval := Certified.checkedSnell_ideal_discriminant_error half view eta out hcheck
    ideal e hv he ⟨by linarith, hc1⟩
  linarith [(abs_le.mp (heval.trans hbudget)).1]

open Certified Transport in
/-- At exact matched index the decoded real reference is the normalized
antipodal view for every clamped incidence. The directional certificate
therefore bounds error against the atom without a half-vector error term. -/
theorem checkedTransmission_matched_error (half view : BitVec3)
    (out : TransmissionRoundoffCertificate)
    (h : certifyTransmissionRoundoff half view oneBits = some out)
    (k : Fin 3) :
    |(transmittedF32 half view oneBits (snellCosineF32 half view)).realVector k -
      normalizedReal (fun j => -view.realVector j) k| ≤ (out.error : ℝ) := by
  have hone : value oneBits = 1 := by decide +kernel
  let c : ℝ := value (snellCosineF32 half view)
  have hc : 0 ≤ c := by
    have hcQ := (clampUnitF32_range (half.dotF32 view)).2.1
    exact (Rat.cast_nonneg (K := ℝ)).2 hcQ
  have hr : snellRoot 1 c = c := by
    unfold snellRoot
    rw [show (1 : ℝ) - 1^2*(1-c^2) = c^2 by ring, Real.sqrt_sq hc]
  have hraw : transmissionRawReference half view oneBits = fun j => -view.realVector j := by
    unfold transmissionRawReference
    rw [hone]
    push_cast
    change snellRawFromCos 1 c view.realVector half.realVector = _
    funext j
    simp [snellRawFromCos, snellScale, hr]
  simpa only [hraw] using (certifyTransmissionRoundoff_sound half view oneBits out h).2 k

/-- The Snell half-vector coefficient is small throughout the native dispatch
interval, including arbitrarily close to critical incidence. -/
theorem nearMatched_snellScale_bound (eta c : ℝ)
    (heta : |eta - 1| ≤ 1/10000) (hc : 0 ≤ c)
    (hg : 0 ≤ 1 - eta^2 * (1-c^2)) :
    |Transport.snellScale eta c| ≤ 1/64 := by
  obtain ⟨hl, hu⟩ := abs_le.mp heta
  have he0 : 0 ≤ eta := by linarith
  have hesum : |eta + 1| ≤ 20001/10000 := by rw [abs_of_nonneg (by linarith)]; linarith
  have he2 : |eta^2 - 1| ≤ (1/10000 : ℝ)*(20001/10000) := by
    rw [show eta^2 - 1 = (eta - 1)*(eta + 1) by ring, abs_mul]
    exact mul_le_mul heta hesum (abs_nonneg _) (by norm_num)
  let a := eta*c
  let b := Transport.snellRoot eta c
  have ha : 0 ≤ a := mul_nonneg he0 hc
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : a^2 - b^2 = eta^2 - 1 := by
    dsimp [a, b, Transport.snellRoot]
    rw [Real.sq_sqrt hg]
    ring
  have hsum : |a-b| ≤ a+b := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff : |a-b|^2 ≤ |a^2-b^2| := by
    rw [show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb), pow_two]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  rw [hsq] at hdiff
  change |a-b| ≤ _
  by_contra! h
  nlinarith [hdiff.trans he2, sq_nonneg (|a-b| - 1/64)]

/-- A transmitted direction in the native near-match interval differs from
the antipodal view by at most 1/60 per component in the ideal arithmetic. -/
theorem nativeNearMatchedEta_transmitted_bound (eta : Bits)
    (hf : exponent eta < 255) (hs : sign eta = false) (h : nativeNearMatchedEta eta)
    (view half : Transport.Vec) (hv : Transport.dot view view = 1)
    (hh : Transport.dot half half = 1) (hc : 0 ≤ Transport.dot view half)
    (hg : 0 ≤ 1 - ((value eta : Rat) : ℝ)^2 * (1-(Transport.dot view half)^2))
    (i : Fin 3) :
    |Transport.transmitted (value eta : ℝ) view half i + view i| ≤ 1/60 := by
  have hcoord (v : Transport.Vec) (hu : Transport.dot v v = 1) (j : Fin 3) :
      |v j| ≤ 1 := by
    unfold Transport.dot at hu
    rw [abs_le]
    have h0 := sq_nonneg (v 0)
    have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2)
    fin_cases j
    · change -1 ≤ v 0 ∧ v 0 ≤ 1
      constructor <;> nlinarith
    · change -1 ≤ v 1 ∧ v 1 ≤ 1
      constructor <;> nlinarith
    · change -1 ≤ v 2 ∧ v 2 ≤ 1
      constructor <;> nlinarith
  have he := nativeNearMatchedEta_error eta hf hs h
  have hscale := nearMatched_snellScale_bound _ _ he hc hg
  have hrew : Transport.transmitted (value eta : ℝ) view half i + view i =
      Transport.snellScale (value eta : ℝ) (Transport.dot view half) * half i -
        ((value eta : ℝ)-1)*view i := by unfold Transport.transmitted; ring
  rw [hrew]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have hhalf := mul_le_mul hscale (hcoord half hh i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/64)
  have hview := mul_le_mul he (hcoord view hv i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/10000)
  linarith only [hhalf, hview]

/-- Above the view-cosine margin, ideal near-match refraction stays strictly
in the lower hemisphere whenever its Snell discriminant is nonnegative. -/
theorem nativeNearMatchedEta_transmitted_below (eta : Bits)
    (hf : exponent eta < 255) (hs : sign eta = false) (h : nativeNearMatchedEta eta)
    (view half : Transport.Vec) (hv : Transport.dot view view = 1)
    (hh : Transport.dot half half = 1) (hc : 0 ≤ Transport.dot view half)
    (hg : 0 ≤ 1 - ((value eta : Rat) : ℝ)^2 * (1-(Transport.dot view half)^2))
    (hmargin : 1/60 < view 2) :
    Transport.transmitted (value eta : ℝ) view half 2 < 0 := by
  have hbound := nativeNearMatchedEta_transmitted_bound eta hf hs h view half hv hh hc hg 2
  linarith [(abs_le.mp hbound).2]

/-- SPEC: MaterialX.PBRSpec.md L319-350
Proposed conservative response scale. Keep the active compensated scale and
leave a dyadic margin when the current native scale would cap or fall back. -/
def guardedNativeScale (up : Rat) : Rat :=
  if 1 ≤ up ∨ 1 ≤ Binary64.roundedValue (up + scaleReserve) then 1023/1024
  else binary64NativeScale up

/-- The promoted table lookup and guarded scale preserve measurability of
the three native lookup encodings, including the fallback branch. -/
theorem guardedNativeScale_promotedBitLookup_measurable
    (entry : Nat → Nat → Nat → Rat) (mu alpha eta : (ℝ × ℝ) → Bits)
    (hm : Measurable (fun p => (mu p).toNat))
    (ha : Measurable (fun p => (alpha p).toNat))
    (he : Measurable (fun p => (eta p).toNat)) :
    Measurable (fun p => guardedNativeScale (promotedBitLookup entry (mu p) (alpha p) (eta p))) := by
  let input := fun p => ((mu p).toNat, (alpha p).toNat, (eta p).toNat)
  have hi : Measurable input := hm.prodMk (ha.prodMk he)
  let scale : Nat × Nat × Nat → Rat := fun w =>
    guardedNativeScale (promotedBitLookup entry
      (UInt32.ofNat w.1) (UInt32.ofNat w.2.1) (UInt32.ofNat w.2.2))
  simpa [scale, input, Function.comp_def] using (measurable_of_countable scale).comp hi

theorem guardedNativeScale_cast_headroom (up : Rat) (ideal precast result : ℝ)
    (hl : 1/2 ≤ up) (hsingle : ideal ≤ 1)
    (hcert : up < 1 → ideal ≤ (up : ℝ))
    (hpre : precast ≤ (guardedNativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2)
    (hcast : result ≤ (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ)) :
    result ≤ 1 - 1/4096 := by
  have hp : precast ≤ 1 - 1/3072 := by
    by_cases hg : 1 ≤ up ∨ 1 ≤ Binary64.roundedValue (up + scaleReserve)
    · have hs : precast ≤ (1023/1024)*ideal + (scaleReserve : ℝ)/2 := by
        simpa [guardedNativeScale, hg] using hpre
      have hn : (1023/1024 : ℝ) + (scaleReserve : ℝ)/2 ≤ 1 - 1/3072 := by
        norm_num [scaleReserve]
      linarith
    · have hlt : up < 1 := lt_of_not_ge (fun h => hg (Or.inl h))
      have hcap : Binary64.roundedValue (up + scaleReserve) ≤ 1 :=
        le_of_not_ge (fun h => hg (Or.inr h))
      have hs : precast ≤ (binary64NativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2 := by
        simpa [guardedNativeScale, hg] using hpre
      have hs0 : 0 ≤ (binary64NativeScale up : ℝ) := by
        exact_mod_cast binary64_scale_nonneg up hl
      have hhead := (Rat.cast_le (K := ℝ)).2 (uncapped_native_reserve_headroom up hl hlt hcap)
      push_cast at hhead
      have hn : 1 - (scaleReserve : ℝ)/2 + 2/2^53 ≤ 1 - 1/3072 := by
        norm_num [scaleReserve]
      linarith only [hs, hhead, hn, mul_le_mul_of_nonneg_left (hcert hlt) hs0]
  have hu : (0 : ℝ) ≤ 1 + (pow2 (-24) : ℝ) := by unfold pow2; positivity
  have ha : (0 : ℝ) ≤ (pow2 (-150) : ℝ) := by unfold pow2; positivity
  have hn : (1+(pow2 (-24) : ℝ))*(1-1/3072) + 8*(pow2 (-150) : ℝ) ≤ 1-1/4096 := by
    norm_num [pow2]
  nlinarith only [hcast, hn, mul_le_mul_of_nonneg_left hp hu,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha]

theorem guardedNativeScale_cast_reserve (up : Rat) (ideal precast result : ℝ)
    (hl : 1/2 ≤ up) (hsingle : ideal ≤ 1)
    (hcert : up < 1 → ideal ≤ (up : ℝ))
    (hpre : precast ≤ (guardedNativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2)
    (hcast : result ≤ (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ)) :
    result ≤ 1 :=
  (guardedNativeScale_cast_headroom up ideal precast result hl hsingle hcert hpre hcast).trans (by norm_num)

/-- LightRT returns zero when either finite prepared cosine fails the
positive-view or positive-light guard. The modeled pre-cast path also gives
zero on these inputs with its zero fallback. -/
theorem reflectionPrecast64_rejected_cosine (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale v l : Rat) (hv : toRat nv = some v) (hl : toRat nl = some l)
    (hguard : v ≤ 0 ∨ l ≤ 0) :
    (reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale).getD 0 = 0 := by
  have hnot : ¬ (0 < v ∧ 0 < l) := by
    intro h
    exact hguard.elim (not_lt_of_ge · h.1) (not_lt_of_ge · h.2)
  simp [reflectionPrecast64, hv, hl, hnot]

/-- The modeled pre-cast schedule with a zero fallback is measurable,
including points where the partial evaluator rejects the input. -/
theorem reflectionPrecast64_getD_zero_measurable (word : (ℝ × ℝ) → Fin 8 → Bits)
    (scale : (ℝ × ℝ) → Rat)
    (hw : ∀ j, Measurable (fun p => (word p j).toNat))
    (hs : Measurable scale) :
    Measurable (fun p => (reflectionPrecast64
      (word p 0) (word p 1) (word p 2) (word p 3)
      (word p 4) (word p 5) (word p 6) (word p 7) (scale p)).getD 0) := by
  let inputs := fun p => ((fun j => (word p j).toNat), scale p)
  have hi : Measurable inputs := (measurable_pi_iff.mpr hw).prodMk hs
  let evaluate : (Fin 8 → Nat) × Rat → Rat := fun x =>
    (reflectionPrecast64
      (UInt32.ofNat (x.1 0)) (UInt32.ofNat (x.1 1))
      (UInt32.ofNat (x.1 2)) (UInt32.ofNat (x.1 3))
      (UInt32.ofNat (x.1 4)) (UInt32.ofNat (x.1 5))
      (UInt32.ofNat (x.1 6)) (UInt32.ofNat (x.1 7)) x.2).getD 0
  have he : Measurable evaluate := measurable_of_countable _
  simpa [evaluate, inputs, Function.comp_def] using he.comp hi

/-- A successful native reflection schedule has a measurable pre-cast
response when each prepared binary32 encoding and the selected scale
are measurable. -/
theorem reflectionPrecast64_measurable (word : (ℝ × ℝ) → Fin 8 → Bits)
    (scale q : (ℝ × ℝ) → Rat)
    (hw : ∀ j, Measurable (fun p => (word p j).toNat))
    (hs : Measurable scale)
    (h : ∀ p, reflectionPrecast64
      (word p 0) (word p 1) (word p 2) (word p 3)
      (word p 4) (word p 5) (word p 6) (word p 7) (scale p) = some (q p)) :
    Measurable q := by
  simpa only [h, Option.getD_some] using
    reflectionPrecast64_getD_zero_measurable word scale hw hs

/-- A measurable nonnegative pre-cast channel has an integrable saturated
binary32 output on the outgoing cosine measure. -/
theorem saturated_outgoing_response_integrable (q : (ℝ × ℝ) → Rat)
    (hm : Measurable q) (hq : ∀ p, 0 ≤ q p) :
    Integrable (fun p => (value (roundRat (saturateResponse (q p)) false).bits : ℝ))
      Transport.outgoingCosineMeasure := by
  let cast : Rat → ℝ := fun x => value (roundRat (saturateResponse x) false).bits
  have hc : Measurable cast := measurable_of_countable _
  apply Integrable.of_bound (hc.comp hm).aestronglyMeasurable (magnitudeRat maxFinite : ℝ)
  filter_upwards with p
  have hf := saturated_round_finite (q p) (hq p)
  simpa only [cast, Function.comp_def, Real.norm_eq_abs, Rat.cast_abs] using
    (Rat.cast_le (K := ℝ)).2 (finite_abs_bound _ hf)

private theorem outgoing_precast_integrable (q : (ℝ × ℝ) → Rat)
    (ideal : (ℝ × ℝ) → ℝ) (scale error : ℝ)
    (hm : Measurable q) (hq : ∀ p, 0 ≤ q p)
    (hi : Integrable ideal Transport.outgoingCosineMeasure)
    (hupper : ∀ᵐ p ∂Transport.outgoingCosineMeasure, (q p : ℝ) ≤ scale*ideal p + error) :
    Integrable (fun p => (q p : ℝ)) Transport.outgoingCosineMeasure := by
  have hcast : Measurable (fun x : Rat => (x : ℝ)) := measurable_of_countable _
  apply ((hi.const_mul scale).add (integrable_const error)).mono' (hcast.comp hm).aestronglyMeasurable
  filter_upwards [hupper] with p hp
  change ‖(q p : ℝ)‖ ≤ scale*ideal p + error
  simpa only [Real.norm_of_nonneg ((Rat.cast_nonneg (K := ℝ)).2 (hq p))] using hp

/-- The regular ideal outgoing responses supply the reference integrals
for either guarded scale branch. -/
theorem guarded_regular_outgoing_integral_le (up : Rat) (mu alpha eta : ℝ)
    (r t : (ℝ × ℝ) → Rat) (errorR errorT : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1)
    (hl : 1/2 ≤ up)
    (hcert : up < 1 → Certified.visibleNormalAlbedo mu alpha eta ≤ (up : ℝ))
    (hr : ∀ p, 0 ≤ r p) (ht : ∀ p, 0 ≤ t p)
    (hmr : Measurable r) (hmt : Measurable t)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ)/8) :
    let view := Certified.albedoView mu
    let s := Transport.transmissionOutgoingSlope eta view '' Transport.regularTransmissionSlopes eta view
    let idealR := fun p => Transport.outgoingReflectionPower alpha eta view p / Transport.slopeHalf p 2
    let idealT := s.indicator (fun p =>
      Transport.outgoingTransmissionPower alpha eta view p / Transport.slopeHalf p 2)
    (∀ᵐ p ∂Transport.outgoingCosineMeasure, (r p : ℝ) ≤ (guardedNativeScale up : ℝ)*idealR p + errorR) →
    (∀ᵐ p ∂Transport.outgoingCosineMeasure, (t p : ℝ) ≤ (guardedNativeScale up : ℝ)*idealT p + errorT) →
    (∫ p, (value (roundRat (saturateResponse (r p)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) +
      (∫ p, (value (roundRat (saturateResponse (t p)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) ≤ 1 := by
  intro view s idealR idealT hR hT
  obtain ⟨hIR, hIT, hsum⟩ := Transport.regular_outgoing_response_integrals mu alpha eta hmu hmu1 ha he he1
  change (∫ p, idealR p ∂Transport.outgoingCosineMeasure) +
    (∫ p, idealT p ∂Transport.outgoingCosineMeasure) = _ at hsum
  have hir := outgoing_precast_integrable r idealR _ errorR hmr hr hIR hR
  have hit := outgoing_precast_integrable t idealT _ errorT hmt ht hIT hT
  have hpre := outgoing_lobes_integral_reserve _ _ idealR idealT (guardedNativeScale up : ℝ)
    errorR errorT hir hit hIR hIT hR hT herrors
  rw [hsum] at hpre
  exact guardedNativeScale_cast_reserve up _ _ _ hl
    (Certified.visibleNormalAlbedo_unit mu alpha eta hmu ha he.le).2 hcert hpre
    (saturated_outgoing_lobes_integral_upper r t hr ht hir hit
      (saturated_outgoing_response_integrable r hmr hr)
      (saturated_outgoing_response_integrable t hmt ht))

/-- At matched index, the visible Smith mask cancels the positive view
cosine and requires one root. -/
theorem matchedTransmissionPower_single_root (alpha : ℝ) (view : Transport.Vec)
    (hv : 0 < view 2) :
    Transport.matchedTransmissionPower alpha view =
      (view 2 + Certified.anisotropicRoot alpha alpha (view 0) (view 1) (view 2)) /
        (2 * Certified.anisotropicRoot alpha alpha (view 0) (view 1) (view 2)) := by
  unfold Transport.matchedTransmissionPower Certified.anisotropicMask
  rw [if_neg (not_le.mpr hv)]
  have hroot : Certified.anisotropicRoot alpha alpha (-view 0) (-view 1) (view 2) =
      Certified.anisotropicRoot alpha alpha (view 0) (view 1) (view 2) := by
    unfold Certified.anisotropicRoot
    congr 1
    ring
  rw [hroot]
  have hr : 0 < Certified.anisotropicRoot alpha alpha (view 0) (view 1) (view 2) :=
    hv.trans_le (Certified.anisotropicRoot_ge _ _ _ _ _ hv.le)
  field_simp [hv.ne', hr.ne'] <;> ring

/-- The guarded exact-match reflection integral vanishes even when the
prepared response is totalized with zero at rejected directions. -/
theorem guarded_matched_reflection_integral_zero
    (alpha hz nv nl vh tint : (ℝ × ℝ) → Bits) (scale : (ℝ × ℝ) → Rat) :
    (∫ p, (value ((saturatedDielectricReflection64 (alpha p) (hz p) (nv p) (nl p)
      (vh p) oneBits (tint p) (scale p)).getD 0) : ℝ) ∂Transport.outgoingCosineMeasure) = 0 := by
  have hzero : value (0 : Bits) = 0 := by decide +kernel
  simp only [saturatedDielectricReflection64_matched_getD_zero, hzero, Rat.cast_zero, integral_zero]

/-- Selection mass for equally weighted 24-bit output words with the
native strict comparison. It does not assume independence of PCG draws. -/
def uniform24SelectionMass (threshold : Rat) : Rat :=
  (((Finset.range 16777216).filter
    (fun j => value (Certified.uniform24Bits j) < threshold)).card : Rat)/16777216

theorem uniform24SelectionMass_eq (threshold : Rat) (h1 : threshold ≤ 1) :
    uniform24SelectionMass threshold = (⌈16777216*threshold⌉₊ : Rat)/16777216 := by
  have hc : ⌈16777216*threshold⌉₊ ≤ 16777216 := Nat.ceil_le.mpr (by norm_num <;> linarith)
  have hset : (Finset.range 16777216).filter
      (fun j => value (Certified.uniform24Bits j) < threshold) =
      Finset.range ⌈16777216*threshold⌉₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      rw [(Certified.uniform24Bits_spec j).2, Nat.mod_eq_of_lt hj] at h
      exact Nat.lt_ceil.mpr (by linarith)
    · intro hj
      have hgrid := hj.trans_le hc
      refine ⟨hgrid, ?_⟩
      rw [(Certified.uniform24Bits_spec j).2, Nat.mod_eq_of_lt hgrid]
      linarith [Nat.lt_ceil.mp hj]
  simp [uniform24SelectionMass, hset]

/-- The native strict selection grid rounds the probability upward by
less than one 24-bit step. -/
theorem uniform24SelectionMass_error (threshold : Rat)
    (h0 : 0 ≤ threshold) (h1 : threshold ≤ 1) :
    threshold ≤ uniform24SelectionMass threshold ∧
      uniform24SelectionMass threshold < threshold+1/16777216 := by
  rw [uniform24SelectionMass_eq threshold h1]
  have hl : 16777216*threshold ≤ (⌈16777216*threshold⌉₊ : Rat) :=
    Nat.ceil_le.mp le_rfl
  have hu := Nat.ceil_lt_add_one_of_gt_neg_one (show (-1 : Rat) < 16777216*threshold by linarith)
  constructor <;> linarith

/-- The effective branch mass is exactly representable in binary32 and
is at least one grid step whenever the decoded threshold is positive. -/
theorem uniform24SelectionMass_binary32 (threshold : Rat)
    (h0 : 0 < threshold) (h1 : threshold ≤ 1) :
    ∃ bits : Bits, exponent bits < 255 ∧ value bits = uniform24SelectionMass threshold ∧
      1/16777216 ≤ value bits ∧ value bits ≤ 1 := by
  let n := ⌈16777216*threshold⌉₊
  have hn : n ≤ 16777216 := Nat.ceil_le.mpr (by norm_num <;> linarith)
  have hn0 : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have heq : uniform24SelectionMass threshold = (n : Rat)/16777216 :=
    uniform24SelectionMass_eq threshold h1
  have hl : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : (n : Rat) ≤ 16777216 := by exact_mod_cast hn
  by_cases hend : n = 16777216
  · refine ⟨oneBits, by decide +kernel, ?_, ?_, ?_⟩
    · rw [oneBits_value, heq, hend]
      norm_num
    · rw [oneBits_value]
      norm_num
    · rw [oneBits_value]
  · have hnlt := lt_of_le_of_ne hn hend
    obtain ⟨hf, hv⟩ := Certified.uniform24Bits_spec n
    rw [Nat.mod_eq_of_lt hnlt] at hv
    refine ⟨Certified.uniform24Bits n, hf, hv.trans heq.symm, ?_, ?_⟩
    · rw [hv]
      linarith
    · rw [hv]
      linarith

/-- One predecessor step suffices when nearest rounding crosses a known
upper bound on the exact quotient. -/
def round32BelowCap (q cap : Rat) : Bits :=
  let rounded := (roundRat q false).bits
  if cap < value rounded then nextDown rounded else rounded

theorem round32BelowCap_bounds (q cap : Rat) (hq0 : 0 ≤ q) (hq : q ≤ cap)
    (hf : |q| < magnitudeRat maxFinite+pow2 103)
    (hm : nearestMagnitude |q| < maxFinite) :
    exponent (round32BelowCap q cap) < 255 ∧
      0 ≤ value (round32BelowCap q cap) ∧ value (round32BelowCap q cap) ≤ cap := by
  let m := nearestMagnitude |q|
  have hbits : (roundRat q false).bits = pack false m := by
    rw [roundRat_bits_of_abs q false hf]
    simp [m, not_lt.mpr hq0]
  have hrounded : value (roundRat q false).bits = magnitudeRat m := by
    rw [hbits]
    simpa using value_pack false m hm.le
  dsimp only [round32BelowCap]
  split_ifs with h
  · have hprev := (roundRat_neighbors q false hf hm).1
    have hprevf : exponent (nextDown (roundRat q false).bits) < 255 := by
      rw [hbits]
      exact (neighbors_finite false m hm).1
    have hm0 : m ≠ 0 := by
      intro hz
      rw [hrounded, hz, magnitudeRat_zero] at h
      linarith
    have hprev0 : 0 ≤ value (nextDown (roundRat q false).bits) := by
      rw [hbits, nextDown_pack false m hm.le]
      simp only [Bool.false_eq_true, if_false, if_neg hm0]
      have hv := value_pack false (m-1) (show m-1 ≤ maxFinite by omega)
      simpa [hv] using magnitudeRat_nonneg (m-1)
    exact ⟨hprevf, hprev0, hprev.trans hq⟩
  · exact ⟨roundRat_finite_below_overflow q hf false,
      by rw [hrounded]; exact magnitudeRat_nonneg _, le_of_not_gt h⟩

/-- Weighting the rounded matched-sample mixture factor by the decoded
selection probability cancels the reciprocal probability in its error
budget. This uses the decoded probability as the expectation weight. -/
theorem matched_mixture_weighted_upper (mask glass probability : Bits)
    (hm : exponent mask < 255) (hg : exponent glass < 255) (hp : exponent probability < 255)
    (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hg0 : 0 ≤ value glass) (hg1 : value glass ≤ 1)
    (hp0 : 0 < value probability) (hp1 : value probability ≤ 1)
    (hquot : |value (mul mask glass).bits / value probability| <
      magnitudeRat maxFinite + pow2 103) :
    let product := (mul mask glass).bits
    let factor := (div product probability).bits
    exponent factor < 255 ∧ 0 ≤ value factor ∧
      value probability * value factor ≤
        (1+pow2 (-24))^2 * (value mask*value glass) + (2+pow2 (-24))*pow2 (-150) := by
  intro product factor
  have hmprod0 := mul_nonneg hm0 hg0
  have hmprod1 : value mask*value glass ≤ 1 := by
    simpa using mul_le_mul hm1 hg1 hg0 (by norm_num : (0 : Rat) ≤ 1)
  have hmax : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by decide +kernel
  have hprodFin : |value mask*value glass| < magnitudeRat maxFinite+pow2 103 := by
    rw [abs_of_nonneg hmprod0]
    exact hmprod1.trans_lt hmax
  obtain ⟨hpf, hperr⟩ := mul_global_error mask glass hm hg hprodFin
  have hprod0 : 0 ≤ value product := by
    dsimp only [product]
    rw [mul_of_finite mask glass hm hg]
    exact (roundRat_unit_interval _ hmprod0 hmprod1 _).1
  have hpz : isZero probability = false := by
    cases hz : isZero probability
    · rfl
    · have hzero := (finite_value_zero_iff probability hp).2 hz
      linarith
  obtain ⟨hff, hferr⟩ := div_global_error product probability hpf hp hpz hquot
  have hq0 := div_nonneg hprod0 hp0.le
  rw [abs_of_nonneg hmprod0] at hperr
  rw [abs_of_nonneg hq0] at hferr
  let u := pow2 (-24)
  let tiny := pow2 (-150)
  have hprod : value product ≤ (1+u)*(value mask*value glass)+tiny := by
    have hh := (abs_le.mp hperr).2
    change value product - value mask*value glass ≤ u*(value mask*value glass)+tiny at hh
    linarith only [hh]
  have hfactor : value factor ≤ (1+u)*(value product/value probability)+tiny := by
    have hh := (abs_le.mp hferr).2
    change value factor - value product/value probability ≤ u*(value product/value probability)+tiny at hh
    linarith only [hh]
  have weighted := mul_le_mul_of_nonneg_left hfactor hp0.le
  have hcancel : value probability*((1+u)*(value product/value probability)+tiny) =
      (1+u)*value product+value probability*tiny := by field_simp [hp0.ne']
  rw [hcancel] at weighted
  have hu : 0 ≤ 1+u := by norm_num [u,pow2]
  have ht : 0 ≤ tiny := by norm_num [tiny,pow2]
  have hf0 : 0 ≤ value factor := by
    dsimp only [factor]
    rw [div_of_finite_nonzero product probability hpf hp hpz]
    rcases hq0.eq_or_lt with hz | hpos
    · rw [← hz, roundRat_value_zero]
    · rw [roundRat_value_positive _ hpos (by rwa [abs_of_nonneg hq0] at hquot)]
      exact magnitudeRat_nonneg _
  refine ⟨hff, hf0, ?_⟩
  change value probability*value factor ≤ (1+u)^2*(value mask*value glass)+(2+u)*tiny
  linarith only [weighted, mul_le_mul_of_nonneg_left hprod hu, mul_le_mul_of_nonneg_right hp1 ht]

/-- The one-step minimum of a positive 24-bit branch mass keeps the
corrected mixture quotient finite. Passive tint cannot raise its weighted
output. -/
theorem matched_grid_mixture_tint_upper (mask glass tint : Bits) (threshold : Rat)
    (hm : exponent mask < 255) (hg : exponent glass < 255) (ht : exponent tint < 255)
    (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hg0 : 0 ≤ value glass) (hg1 : value glass ≤ 1)
    (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1)
    (hp0 : 0 < threshold) (hp1 : threshold ≤ 1) :
    ∃ probability : Bits, exponent probability < 255 ∧
      value probability = uniform24SelectionMass threshold ∧
      let factor := (div (mul mask glass).bits probability).bits
      let channel := (mul factor tint).bits
      exponent factor < 255 ∧ exponent channel < 255 ∧ 0 ≤ value channel ∧
      uniform24SelectionMass threshold * value channel ≤
        (1+pow2 (-24))^2 * (value mask*value glass) + (2+pow2 (-24))*pow2 (-150) := by
  obtain ⟨probability, hp, hmass, hpl, hph⟩ := uniform24SelectionMass_binary32 threshold hp0 hp1
  have hp' : 0 < value probability := by linarith only [hpl]
  have hprod1 : value mask*value glass ≤ 1 := by
    simpa using mul_le_mul hm1 hg1 hg0 (by norm_num : (0 : Rat) ≤ 1)
  have hproduct : 0 ≤ value (mul mask glass).bits ∧ value (mul mask glass).bits ≤ 1 := by
    rw [mul_of_finite mask glass hm hg]
    exact roundRat_unit_interval _ (mul_nonneg hm0 hg0) hprod1 _
  have hq0 := div_nonneg hproduct.1 hp'.le
  have hq : |value (mul mask glass).bits / value probability| <
      magnitudeRat maxFinite+pow2 103 := by
    rw [abs_of_nonneg hq0]
    have hb : value (mul mask glass).bits / value probability ≤ 16777216 :=
      (div_le_iff₀ hp').2 (by linarith only [hpl, hproduct.2])
    exact hb.trans_lt (by decide +kernel)
  obtain ⟨hf, hf0, hb⟩ := matched_mixture_weighted_upper mask glass probability hm hg hp
    hm0 hm1 hg0 hg1 hp' hph hq
  let factor := (div (mul mask glass).bits probability).bits
  obtain ⟨hc, hc0, hcle⟩ := finite_passive_tint_mul factor tint hf ht hf0 ht0 ht1
  refine ⟨probability, hp, hmass, hf, hc, hc0, ?_⟩
  rw [← hmass]
  exact (mul_le_mul_of_nonneg_left hcle hp'.le).trans hb

/-- Each rounded passive attenuation preserves finiteness and cannot
increase the already rounded matched-sample channel. Factors occur in
native application order. -/
theorem passive_attenuation_fold_upper (channel : Bits) (factors : List Bits)
    (hc : exponent channel < 255) (hc0 : 0 ≤ value channel)
    (hpass : ∀ f ∈ factors, exponent f < 255 ∧ 0 ≤ value f ∧ value f ≤ 1) :
    let result := factors.foldl (fun x f => (mul x f).bits) channel
    exponent result < 255 ∧ 0 ≤ value result ∧ value result ≤ value channel := by
  induction factors generalizing channel with
  | nil => exact ⟨hc, hc0, le_rfl⟩
  | cons f rest ih =>
    obtain ⟨hf, hf0, hf1⟩ := hpass f (by simp)
    obtain ⟨hn, hn0, hnle⟩ := finite_passive_tint_mul channel f hc hf hc0 hf0 hf1
    obtain ⟨hr, hr0, hrle⟩ := ih (mul channel f).bits hn hn0
      (fun g hg => hpass g (List.mem_cons_of_mem f hg))
    exact ⟨hr, hr0, hrle.trans hnle⟩

/-- Passive graph-layer, coat and sheen factors preserve the grid-weighted
matched-mixture upper bound. A skipped attenuation has no list entry. -/
theorem matched_grid_mixture_attenuated_upper (mask glass tint : Bits)
    (threshold : Rat) (attenuation : List Bits)
    (hm : exponent mask < 255) (hg : exponent glass < 255) (ht : exponent tint < 255)
    (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hg0 : 0 ≤ value glass) (hg1 : value glass ≤ 1)
    (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1)
    (hp0 : 0 < threshold) (hp1 : threshold ≤ 1)
    (hpass : ∀ f ∈ attenuation, exponent f < 255 ∧ 0 ≤ value f ∧ value f ≤ 1) :
    ∃ probability : Bits, exponent probability < 255 ∧
      value probability = uniform24SelectionMass threshold ∧
      let factor := (div (mul mask glass).bits probability).bits
      let channel := (mul factor tint).bits
      let result := attenuation.foldl (fun x f => (mul x f).bits) channel
      exponent result < 255 ∧ 0 ≤ value result ∧
      uniform24SelectionMass threshold * value result ≤
        (1+pow2 (-24))^2 * (value mask*value glass) + (2+pow2 (-24))*pow2 (-150) := by
  obtain ⟨probability, hp, hmass, _, hc, hc0, hb⟩ :=
    matched_grid_mixture_tint_upper mask glass tint threshold hm hg ht hm0 hm1 hg0 hg1
      ht0 ht1 hp0 hp1
  let channel := (mul (div (mul mask glass).bits probability).bits tint).bits
  obtain ⟨hr, hr0, hrle⟩ := passive_attenuation_fold_upper channel attenuation hc hc0 hpass
  have hmass0 : 0 ≤ uniform24SelectionMass threshold :=
    hp0.le.trans (uniform24SelectionMass_error threshold hp0.le hp1).1
  exact ⟨probability, hp, hmass, hr, hr0, (mul_le_mul_of_nonneg_left hrle hmass0).trans hb⟩

/-- Four binary32 half-ULPs of headroom absorb the matched mixture
roundings. The expected attenuated channel is at most one. -/
theorem matched_grid_guarded_mixture_unit (mask glass tint : Bits)
    (threshold : Rat) (attenuation : List Bits)
    (hm : exponent mask < 255) (hg : exponent glass < 255) (ht : exponent tint < 255)
    (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hg0 : 0 ≤ value glass) (hg1 : value glass ≤ 1)
    (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1)
    (hp0 : 0 < threshold) (hp1 : threshold ≤ 1)
    (hpass : ∀ f ∈ attenuation, exponent f < 255 ∧ 0 ≤ value f ∧ value f ≤ 1) :
    ∃ probability : Bits, exponent probability < 255 ∧
      value probability = uniform24SelectionMass threshold ∧
      let guardedMask := (mul 0x3f7ffffc mask).bits
      let factor := (div (mul guardedMask glass).bits probability).bits
      let result := attenuation.foldl (fun x f => (mul x f).bits) (mul factor tint).bits
      exponent result < 255 ∧ 0 ≤ value result ∧
      uniform24SelectionMass threshold * value result ≤ 1 := by
  let cap : Bits := 0x3f7ffffc
  have hcap : value cap = 1-4*pow2 (-24) := by decide +kernel
  have hf : exponent cap < 255 := by decide +kernel
  have hcap0 : 0 ≤ value cap := by decide +kernel
  have hcap1 : value cap ≤ 1 := by decide +kernel
  let guardedMask := (mul cap mask).bits
  obtain ⟨hgm, hgm0, hgml⟩ := finite_passive_tint_mul cap mask hf hm hcap0 hm0 hm1
  have hgm1 := hgml.trans hcap1
  obtain ⟨probability, hp, hmass, hfin, hres0, hb⟩ :=
    matched_grid_mixture_attenuated_upper guardedMask glass tint threshold attenuation
      hgm hg ht hgm0 hgm1 hg0 hg1 ht0 ht1 hp0 hp1 hpass
  have hprod : value guardedMask*value glass ≤ value cap := by
    have hh := mul_le_mul_of_nonneg_left hg1 hgm0
    exact (by simpa only [mul_one] using hh : value guardedMask*value glass ≤ value guardedMask).trans hgml
  have hrate : (0 : Rat) ≤ (1+pow2 (-24))^2 := sq_nonneg _
  have hn : (1+pow2 (-24))^2*value cap+(2+pow2 (-24))*pow2 (-150) ≤ 1 := by
    rw [hcap]
    decide +kernel
  have hscaled := mul_le_mul_of_nonneg_left hprod hrate
  exact ⟨probability, hp, hmass, hfin, hres0, by linarith only [hb, hscaled, hn]⟩

/-- The matched overlay projects glass, tint and layer encodings to
passive factors before using the guarded mixture. -/
theorem matched_grid_clamped_mixture_unit (mask glass tint : Bits)
    (threshold : Rat) (attenuation : List Bits)
    (hm : exponent mask < 255) (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hp0 : 0 < threshold) (hp1 : threshold ≤ 1) :
    ∃ probability : Bits, exponent probability < 255 ∧
      value probability = uniform24SelectionMass threshold ∧
      let guardedMask := (mul 0x3f7ffffc mask).bits
      let factor := (div (mul guardedMask (Certified.clampUnitF32 glass)).bits probability).bits
      let result := (attenuation.map Certified.clampUnitF32).foldl
        (fun x f => (mul x f).bits) (mul factor (Certified.clampUnitF32 tint)).bits
      exponent result < 255 ∧ 0 ≤ value result ∧
      uniform24SelectionMass threshold * value result ≤ 1 := by
  obtain ⟨hg, hg0, hg1⟩ := Certified.clampUnitF32_range glass
  obtain ⟨ht, ht0, ht1⟩ := Certified.clampUnitF32_range tint
  apply matched_grid_guarded_mixture_unit _ _ _ _ _ hm hg ht hm0 hm1 hg0 hg1 ht0 ht1 hp0 hp1
  intro f hf
  obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hf
  exact Certified.clampUnitF32_range raw

/-- The capped matched sample fits its assigned glass budget, including
when the rounded numerator or quotient is subnormal. -/
theorem matched_grid_clamped_mixture_glass_upper (mask glass tint : Bits)
    (threshold : Rat) (attenuation : List Bits)
    (hm : exponent mask < 255) (hm0 : 0 ≤ value mask) (hm1 : value mask ≤ 1)
    (hp0 : 0 < threshold) (hp1 : threshold ≤ 1) :
    ∃ probability : Bits, exponent probability < 255 ∧
      value probability = uniform24SelectionMass threshold ∧
      let weight := Certified.clampUnitF32 glass
      let guardedMask := (mul 0x3f7ffffc mask).bits
      let q := value (mul weight guardedMask).bits / value probability
      let cap := value weight / value probability
      let factor := round32BelowCap q cap
      let result := (attenuation.map Certified.clampUnitF32).foldl
        (fun x f => (mul x f).bits) (mul factor (Certified.clampUnitF32 tint)).bits
      exponent result < 255 ∧ 0 ≤ value result ∧
      uniform24SelectionMass threshold * value result ≤ value weight := by
  obtain ⟨probability, hp, hmass, hpl, _⟩ := uniform24SelectionMass_binary32 threshold hp0 hp1
  have hpPos : 0 < value probability := lt_of_lt_of_le (by norm_num) hpl
  let weight := Certified.clampUnitF32 glass
  let guardedMask := (mul 0x3f7ffffc mask).bits
  obtain ⟨hg, hg0, hg1⟩ := Certified.clampUnitF32_range glass
  obtain ⟨hgm, hgm0, hgml⟩ := finite_passive_tint_mul 0x3f7ffffc mask
    (by decide +kernel) hm (by decide +kernel) hm0 hm1
  have hgm1 : value guardedMask ≤ 1 := hgml.trans (by decide +kernel)
  obtain ⟨_, hn0, hn⟩ := finite_passive_tint_mul weight guardedMask hg hgm hg0 hgm0 hgm1
  let q := value (mul weight guardedMask).bits / value probability
  let cap := value weight / value probability
  have hq0 : 0 ≤ q := div_nonneg hn0 hpPos.le
  have hq : q ≤ cap := div_le_div_of_nonneg_right hn hpPos.le
  have hqMax : q ≤ 16777216 := by
    apply (div_le_iff₀ hpPos).2
    linarith only [hn, hg1, hpl]
  have hoverflow : |q| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_nonneg hq0]
    exact hqMax.trans_lt (by decide +kernel)
  have hnear : nearestMagnitude |q| < maxFinite := by
    rw [abs_of_nonneg hq0]
    apply lt_of_le_of_ne (nearestMagnitude_le_max q hq0)
    intro heq
    have hval : magnitudeRat 0x4b800000 = 16777216 := by decide +kernel
    have hle := nearestMagnitude_le_representable q hq0 0x4b800000
      (by decide +kernel) (hval ▸ hqMax)
    rw [heq] at hle
    exact (not_le_of_gt (by decide +kernel : magnitudeRat 0x4b800000 < magnitudeRat maxFinite)) hle
  obtain ⟨hf, hf0, hfcap⟩ := round32BelowCap_bounds q cap hq0 hq hoverflow hnear
  let factor := round32BelowCap q cap
  obtain ⟨ht, ht0, ht1⟩ := Certified.clampUnitF32_range tint
  obtain ⟨hc, hc0, hcl⟩ := finite_passive_tint_mul factor
    (Certified.clampUnitF32 tint) hf ht hf0 ht0 ht1
  have hpass : ∀ f ∈ attenuation.map Certified.clampUnitF32,
      exponent f < 255 ∧ 0 ≤ value f ∧ value f ≤ 1 := by
    intro f hf
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hf
    exact Certified.clampUnitF32_range raw
  obtain ⟨hr, hr0, hrl⟩ := passive_attenuation_fold_upper _ _ hc hc0 hpass
  refine ⟨probability, hp, hmass, hr, hr0, ?_⟩
  rw [← hmass, mul_comm]
  exact (le_div_iff₀ hpPos).mp (hrl.trans (hcl.trans hfcap))

/-- At zero metalness, the native opaque dielectric share uses a rounded
complement of transmission. A positive subnormal transmission rounds that
complement to one, so the two decoded allocations already exceed one. -/
theorem native_dielectric_allocation_sum_can_exceed_one :
    let metal : Bits := 0
    let trans : Bits := 1
    let dielectric := (sub oneBits metal).bits
    let opaqueShare := (mul dielectric (sub oneBits trans).bits).bits
    let glass := (mul dielectric trans).bits
    1 < value opaqueShare + value glass := by
  decide +kernel

/-- Keep the rounded opaque allocation when it fits the remaining budget.
A cap that lies between two binary32 values is rounded downward. -/
def guardedOpaqueAllocation (opaqueShare glass : Bits) : Bits :=
  let remaining := 1 - value (Certified.clampUnitF32 glass)
  round32BelowCap (min (value (Certified.clampUnitF32 opaqueShare)) remaining) remaining

theorem guardedOpaqueAllocation_budget (opaqueShare glass : Bits) :
    exponent (guardedOpaqueAllocation opaqueShare glass) < 255 ∧
      0 ≤ value (guardedOpaqueAllocation opaqueShare glass) ∧
      value (guardedOpaqueAllocation opaqueShare glass) + value (Certified.clampUnitF32 glass) ≤ 1 := by
  obtain ⟨_, ho0, ho1⟩ := Certified.clampUnitF32_range opaqueShare
  obtain ⟨_, hg0, hg1⟩ := Certified.clampUnitF32_range glass
  let remaining := 1 - value (Certified.clampUnitF32 glass)
  let q := min (value (Certified.clampUnitF32 opaqueShare)) remaining
  have hq0 : 0 ≤ q := le_min ho0 (sub_nonneg.mpr hg1)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans ho1
  have hoverflow : |q| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_nonneg hq0]
    exact hq1.trans_lt (by decide +kernel)
  have hnear : nearestMagnitude |q| < maxFinite := by
    rw [abs_of_nonneg hq0]
    apply lt_of_le_of_ne (nearestMagnitude_le_max q hq0)
    intro heq
    have hval : magnitudeRat 0x3f800000 = 1 := by decide +kernel
    have hle := nearestMagnitude_le_representable q hq0 0x3f800000
      (by decide +kernel) (hval ▸ hq1)
    rw [heq] at hle
    exact (not_le_of_gt (by decide +kernel : magnitudeRat 0x3f800000 < magnitudeRat maxFinite)) hle
  obtain ⟨hf, h0, hcap⟩ := round32BelowCap_bounds q remaining hq0 (min_le_right _ _) hoverflow hnear
  exact ⟨hf, h0, (le_sub_iff_add_le.mp hcap)⟩

/-- One binary32 predecessor repairs the subnormal allocation example. -/
theorem guardedOpaqueAllocation_subnormal :
    guardedOpaqueAllocation oneBits 1 = 0x3f7fffff := by
  decide +kernel

/-- The matched glass atom composes with any opaque response whose outgoing
integral is bounded by the guarded opaqueShare allocation. -/
theorem guardedOpaqueAllocation_matched_outgoing_upper (opaqueShare glass : Bits)
    (opaqueEnergy matchedEnergy : ℝ)
    (ho : opaqueEnergy ≤ (value (guardedOpaqueAllocation opaqueShare glass) : ℝ))
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    opaqueEnergy + matchedEnergy ≤ 1 := by
  have h := (Rat.cast_le (K := ℝ)).2 (guardedOpaqueAllocation_budget opaqueShare glass).2.2
  push_cast at h
  exact (add_le_add ho hg).trans h

/-- LightRT's binary32 reciprocal-pi constant. -/
def nativeLambertInvPi : Bits := 0x3ea2f983

/-- A subnormal scale loses its energy bound after nearest rounding of the
Lambert coefficient, even though the reciprocal-pi constant rounds down. -/
theorem native_lambert_subnormal_energy_overrun :
    (value (2 : Bits) : ℝ) < Real.pi * (value (mul 2 nativeLambertInvPi).bits : ℝ) := by
  have hbits : (mul 2 nativeLambertInvPi).bits = 1 := by decide +kernel
  have hval : value (2 : Bits) = 2 * value (1 : Bits) := by decide +kernel
  have hpos : 0 < (value (1 : Bits) : ℝ) := by
    exact_mod_cast (show 0 < value (1 : Bits) by decide +kernel)
  rw [hbits, hval, Rat.cast_mul]
  norm_num only [Rat.cast_ofNat]
  exact mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) hpos

/-- Round the Lambert coefficient downward against the exact product of
the guarded share and the stored reciprocal-pi constant. -/
def guardedLambertCoefficient (opaqueShare glass : Bits) : Bits :=
  let q := value (guardedOpaqueAllocation opaqueShare glass) * value nativeLambertInvPi
  round32BelowCap q q

theorem guardedLambertCoefficient_bounds (opaqueShare glass : Bits) :
    let coefficient := guardedLambertCoefficient opaqueShare glass
    exponent coefficient < 255 ∧ 0 ≤ value coefficient ∧
      Real.pi * (value coefficient : ℝ) ≤ (value (guardedOpaqueAllocation opaqueShare glass) : ℝ) := by
  intro coefficient
  let share := guardedOpaqueAllocation opaqueShare glass
  let q := value share * value nativeLambertInvPi
  obtain ⟨_, hs0, hsum⟩ := guardedOpaqueAllocation_budget opaqueShare glass
  obtain ⟨_, hg0, _⟩ := Certified.clampUnitF32_range glass
  have hs1 : value share ≤ 1 := by dsimp [share]; linarith
  have hinv0 : 0 ≤ value nativeLambertInvPi := by decide +kernel
  have hinv1 : value nativeLambertInvPi ≤ 1 := by decide +kernel
  have hq0 : 0 ≤ q := mul_nonneg hs0 hinv0
  have hq1 : q ≤ 1 := by
    calc
      q ≤ value share * 1 := mul_le_mul_of_nonneg_left hinv1 hs0
      _ ≤ 1 := by simpa using hs1
  have hf : |q| < magnitudeRat maxFinite + pow2 103 := by
    rw [abs_of_nonneg hq0]
    exact hq1.trans_lt (by decide +kernel)
  have hn : nearestMagnitude |q| < maxFinite := by
    rw [abs_of_nonneg hq0]
    apply lt_of_le_of_ne (nearestMagnitude_le_max q hq0)
    intro heq
    have hval : magnitudeRat 0x3f800000 = 1 := by decide +kernel
    have hle := nearestMagnitude_le_representable q hq0 0x3f800000
      (by decide +kernel) (hval ▸ hq1)
    rw [heq] at hle
    exact (not_le_of_gt (by decide +kernel : magnitudeRat 0x3f800000 < magnitudeRat maxFinite)) hle
  obtain ⟨hc, hc0, hcap⟩ := round32BelowCap_bounds q q hq0 le_rfl hf hn
  refine ⟨hc, hc0, ?_⟩
  have hpi : Real.pi * (value nativeLambertInvPi : ℝ) ≤ 1 := by
    have hinv : (value nativeLambertInvPi : ℝ) = 10680707 / 33554432 := by
      rw [show value nativeLambertInvPi = 10680707 / 33554432 by decide +kernel]
      norm_num
    rw [hinv]
    linarith [Real.pi_lt_d20]
  have hcapReal : (value coefficient : ℝ) ≤ (value share : ℝ) * (value nativeLambertInvPi : ℝ) := by
    exact_mod_cast hcap
  have hsReal : 0 ≤ (value share : ℝ) := by exact_mod_cast hs0
  calc
    Real.pi * (value coefficient : ℝ) ≤ Real.pi * ((value share : ℝ) *
        (value nativeLambertInvPi : ℝ)) := mul_le_mul_of_nonneg_left hcapReal Real.pi_pos.le
    _ = (Real.pi * (value nativeLambertInvPi : ℝ)) * (value share : ℝ) := by ring
    _ ≤ (value share : ℝ) := by simpa using mul_le_mul_of_nonneg_right hpi hsReal

/-- The rounded-down coefficient repairs the subnormal Lambert example. -/
theorem guardedLambertCoefficient_subnormal :
    value (guardedLambertCoefficient 2 0) = 0 := by
  decide +kernel

/-- Integrating a constant guarded Lambert channel and adding the matched
atom uses at most the unit material budget. -/
theorem guardedLambert_matched_outgoing_upper (opaqueShare glass : Bits) (matchedEnergy : ℝ)
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ _ : ℝ × ℝ, (value (guardedLambertCoefficient opaqueShare glass) : ℝ)
      ∂Transport.outgoingCosineMeasure) + matchedEnergy ≤ 1 := by
  apply guardedOpaqueAllocation_matched_outgoing_upper opaqueShare glass _ matchedEnergy _ hg
  rw [integral_const, measureReal_def, Transport.outgoingCosineMeasure_univ,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  exact (guardedLambertCoefficient_bounds opaqueShare glass).2.2

/-- Matched-index power is a scalar atom. Any residual native reflection
uses the hemisphere error budget, while the atom contributes its error
and cast rounding once. -/
theorem guarded_matched_outgoing_integral_le (up : Rat) (mu alpha : ℝ)
    (r : (ℝ × ℝ) → Rat) (atom : Rat) (errorR errorAtom : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha)
    (hl : 1/2 ≤ up)
    (hcert : up < 1 → Certified.visibleNormalAlbedo mu alpha 1 ≤ (up : ℝ))
    (hr : ∀ p, 0 ≤ r p) (hatom : 0 ≤ atom)
    (hmr : Measurable r)
    (hR : ∀ᵐ p ∂Transport.outgoingCosineMeasure, (r p : ℝ) ≤ errorR)
    (hAtom : (atom : ℝ) ≤ (guardedNativeScale up : ℝ) *
      Transport.matchedTransmissionPower alpha (Certified.albedoView mu) + errorAtom)
    (hbudget : Real.pi * errorR + errorAtom ≤ (scaleReserve : ℝ)/2) :
    (∫ p, (value (roundRat (saturateResponse (r p)) false).bits : ℝ)
      ∂Transport.outgoingCosineMeasure) +
      (value (roundRat (saturateResponse atom) false).bits : ℝ) ≤ 1 := by
  have hsingle := (Certified.visibleNormalAlbedo_unit mu alpha 1 hmu ha (by norm_num)).2
  rw [Transport.matchedTransmissionPower_eq_visibleNormalAlbedo mu alpha hmu hmu1 ha] at hAtom
  have hir := outgoing_precast_integrable r (fun _ => 0) 0 errorR hmr hr
    (integrable_const 0) (by simpa using hR)
  have hri := outgoing_lobe_integral_upper (fun p => (r p : ℝ)) (fun _ => 0)
    0 errorR hir (integrable_const 0) (by simpa using hR)
  simp only [integral_zero, mul_zero, zero_add] at hri
  apply guardedNativeScale_cast_reserve up (Certified.visibleNormalAlbedo mu alpha 1)
    ((∫ p, (r p : ℝ) ∂Transport.outgoingCosineMeasure) + (atom : ℝ)) _ hl hsingle hcert
  · linarith only [hri, hAtom, hbudget]
  · have hrc := saturated_round_integral_upper Transport.outgoingCosineMeasure r hr hir
      (saturated_outgoing_response_integrable r hmr hr)
    have hmass : Transport.outgoingCosineMeasure.real Set.univ = Real.pi := by
      rw [measureReal_def, Transport.outgoingCosineMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hmass] at hrc
    have hac : (value (roundRat (saturateResponse atom) false).bits : ℝ) ≤
        (1 + (pow2 (-24) : ℝ)) * (atom : ℝ) + (pow2 (-150) : ℝ) := by
      exact_mod_cast saturated_round_upper atom hatom
    have hsmall : (0 : ℝ) ≤ (pow2 (-150) : ℝ) := by unfold pow2; positivity
    have hpi := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) hsmall
    nlinarith only [hrc, hac, hpi]

end MtlxSpec.AlbedoTableCert

namespace MtlxSpec.Binary32

/-- The scalar addition tree of LightRT's reflected material response,
`(diffuse + specular) + (sheen + coat)`, preserves a unit budget when
the decoded inputs leave room for the two intermediate roundings. -/
theorem add_reflected_material_unit (diffuse specular sheen coat : Bits)
    (hd : exponent diffuse < 255) (hs : exponent specular < 255)
    (hh : exponent sheen < 255) (hc : exponent coat < 255)
    (hd0 : 0 ≤ value diffuse) (hs0 : 0 ≤ value specular)
    (hh0 : 0 ≤ value sheen) (hc0 : 0 ≤ value coat)
    (hbudget : value diffuse + value specular + value sheen + value coat ≤ 1 - 2*pow2 (-24)) :
    let left := (add diffuse specular).bits
    let right := (add sheen coat).bits
    exponent (add left right).bits < 255 ∧
      0 ≤ value (add left right).bits ∧ value (add left right).bits ≤ 1 := by
  intro left right
  have hu : (0 : Rat) ≤ pow2 (-24) := by norm_num [pow2]
  have hls : value diffuse + value specular ≤ 1 := by linarith
  have hrs : value sheen + value coat ≤ 1 := by linarith
  have hl0 := add_nonneg hd0 hs0
  have hr0 := add_nonneg hh0 hc0
  have hl2 : |value diffuse + value specular| < 2 := by rw [abs_of_nonneg hl0]; linarith
  have hr2 : |value sheen + value coat| < 2 := by rw [abs_of_nonneg hr0]; linarith
  have hlf : exponent left < 255 := add_small_finite diffuse specular hd hs hl2
  have hrf : exponent right < 255 := add_small_finite sheen coat hh hc hr2
  have hleft := (abs_le.mp (add_small_error diffuse specular hd hs hl2)).2
  have hright := (abs_le.mp (add_small_error sheen coat hh hc hr2)).2
  change value left - (value diffuse + value specular) ≤ pow2 (-24) at hleft
  change value right - (value sheen + value coat) ≤ pow2 (-24) at hright
  have hl : 0 ≤ value left := by
    dsimp only [left]
    rw [add_of_finite diffuse specular hd hs]
    exact (roundRat_unit_interval _ hl0 hls _).1
  have hr : 0 ≤ value right := by
    dsimp only [right]
    rw [add_of_finite sheen coat hh hc]
    exact (roundRat_unit_interval _ hr0 hrs _).1
  have hsum : value left + value right ≤ 1 := by linarith only [hbudget, hleft, hright]
  have hsum2 : |value left + value right| < 2 := by rw [abs_of_nonneg (add_nonneg hl hr)]; linarith
  refine ⟨add_small_finite left right hlf hrf hsum2, ?_⟩
  rw [add_of_finite left right hlf hrf]
  exact roundRat_unit_interval _ (add_nonneg hl hr) hsum _

private theorem add_nonneg_upper (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (h0 : 0 ≤ value x + value y)
    (hb : value x + value y < magnitudeRat maxFinite + pow2 103) :
    exponent (add x y).bits < 255 ∧ 0 ≤ value (add x y).bits ∧
    value (add x y).bits ≤ (1+pow2 (-24))*(value x+value y)+pow2 (-150) := by
  have hf : |value x+value y| < magnitudeRat maxFinite + pow2 103 := by rwa [abs_of_nonneg h0]
  obtain ⟨hi, he⟩ := add_global_error x y hx hy hf
  rw [abs_of_nonneg h0] at he
  have hr : 0 ≤ value (add x y).bits := by
    rw [add_of_finite x y hx hy]
    rcases h0.eq_or_lt with hz | hp
    · rw [← hz, roundRat_value_zero]
    · rw [roundRat_value_positive _ hp hb]
      exact magnitudeRat_nonneg _
  exact ⟨hi, hr, by linarith [(abs_le.mp he).2]⟩

/-- Relative upper bound for LightRT's final reflected material addition tree.
The three exact additions must stay below the binary32 overflow threshold. -/
theorem add_reflected_material_upper (d s h c : Bits)
    (hd : exponent d < 255) (hs : exponent s < 255)
    (hh : exponent h < 255) (hc : exponent c < 255)
    (hl0 : 0 ≤ value d + value s) (hr0 : 0 ≤ value h + value c)
    (hl : value d + value s < magnitudeRat maxFinite + pow2 103)
    (hr : value h + value c < magnitudeRat maxFinite + pow2 103)
    (ht0 : 0 ≤ value (add d s).bits + value (add h c).bits)
    (ht : value (add d s).bits + value (add h c).bits < magnitudeRat maxFinite + pow2 103) :
    let out := (add (add d s).bits (add h c).bits).bits
    exponent out < 255 ∧
    value out ≤ (1+pow2 (-24))^2*(value d+value s+value h+value c) +
      (3+2*pow2 (-24))*pow2 (-150) := by
  obtain ⟨hlf, _, hle⟩ := add_nonneg_upper d s hd hs hl0 hl
  obtain ⟨hrf, _, hre⟩ := add_nonneg_upper h c hh hc hr0 hr
  obtain ⟨hf, _, he⟩ := add_nonneg_upper (add d s).bits (add h c).bits hlf hrf ht0 ht
  have hfactor : (0 : Rat) ≤ 1 + pow2 (-24) := by norm_num [pow2]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hle hre) hfactor
  refine ⟨hf, ?_⟩
  linarith only [he, hsum]

/-- One decoded channel bound suffices for the three overflow premises. -/
theorem add_reflected_material_sums_safe (d s h c : Bits)
    (hd : exponent d < 255) (hs : exponent s < 255)
    (hh : exponent h < 255) (hc : exponent c < 255)
    (hl0 : 0 ≤ value d + value s) (hr0 : 0 ≤ value h + value c)
    (hbudget : value d + value s + value h + value c ≤ magnitudeRat maxFinite / 2) :
    value d + value s < magnitudeRat maxFinite + pow2 103 ∧
    value h + value c < magnitudeRat maxFinite + pow2 103 ∧
    0 ≤ value (add d s).bits + value (add h c).bits ∧
    value (add d s).bits + value (add h c).bits < magnitudeRat maxFinite + pow2 103 := by
  have hmax : 0 < magnitudeRat maxFinite := by decide +kernel
  have hpow : (0 : Rat) < pow2 103 := by decide +kernel
  have hl : value d + value s < magnitudeRat maxFinite + pow2 103 := by linarith
  have hr : value h + value c < magnitudeRat maxFinite + pow2 103 := by linarith
  obtain ⟨_, hln, hle⟩ := add_nonneg_upper d s hd hs hl0 hl
  obtain ⟨_, hrn, hre⟩ := add_nonneg_upper h c hh hc hr0 hr
  refine ⟨hl, hr, add_nonneg hln hrn, ?_⟩
  have hfactor : (0 : Rat) ≤ 1+pow2 (-24) := by norm_num [pow2]
  have hsum := mul_le_mul_of_nonneg_left hbudget hfactor
  have hmargin : (1+pow2 (-24))*(magnitudeRat maxFinite/2)+2*pow2 (-150) <
      magnitudeRat maxFinite+pow2 103 := by decide +kernel
  linarith only [hle, hre, hsum, hmargin]

end MtlxSpec.Binary32

namespace MtlxSpec.AlbedoTableCert
open AlbedoTableLookup Binary32 MeasureTheory

/-- Accumulation contributes two relative rounding factors and an absolute
term proportional to the mass of the outgoing cosine measure. -/
theorem reflected_material_accumulation_integral_upper
    (d s h c : (ℝ × ℝ) → Bits)
    (hpoint : ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      exponent (d p) < 255 ∧ exponent (s p) < 255 ∧
      exponent (h p) < 255 ∧ exponent (c p) < 255 ∧
      0 ≤ value (d p) + value (s p) ∧ 0 ≤ value (h p) + value (c p) ∧
      value (d p) + value (s p) < magnitudeRat maxFinite + pow2 103 ∧
      value (h p) + value (c p) < magnitudeRat maxFinite + pow2 103 ∧
      0 ≤ value (add (d p) (s p)).bits + value (add (h p) (c p)).bits ∧
      value (add (d p) (s p)).bits + value (add (h p) (c p)).bits <
        magnitudeRat maxFinite + pow2 103) :
    let input := fun p => ((value (d p) + value (s p) + value (h p) + value (c p) : Rat) : ℝ)
    let result := fun p => (value (add (add (d p) (s p)).bits (add (h p) (c p)).bits).bits : ℝ)
    Integrable input Transport.outgoingCosineMeasure →
    Integrable result Transport.outgoingCosineMeasure →
    (∫ p, result p ∂Transport.outgoingCosineMeasure) ≤
      (1+(pow2 (-24) : ℝ))^2 * (∫ p, input p ∂Transport.outgoingCosineMeasure) +
        Real.pi * ((3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ)) := by
  intro input result hinput hresult
  apply outgoing_lobe_integral_upper result input _ _ hresult hinput
  filter_upwards [hpoint] with p hp
  obtain ⟨hd, hs, hh, hc, hl0, hr0, hl, hr, ht0, ht⟩ := hp
  have hb := (add_reflected_material_upper (d p) (s p) (h p) (c p)
    hd hs hh hc hl0 hr0 hl hr ht0 ht).2
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb'
  simpa only [input, result, Rat.cast_add] using hb'

/-- A bounded measurable channel gives integrable decoded and accumulated
responses without separate integrability or intermediate overflow premises. -/
theorem reflected_material_bounded_accumulation
    (d s h c : (ℝ × ℝ) → Bits)
    (hpoint : ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      exponent (d p) < 255 ∧ exponent (s p) < 255 ∧
      exponent (h p) < 255 ∧ exponent (c p) < 255 ∧
      0 ≤ value (d p) + value (s p) ∧ 0 ≤ value (h p) + value (c p) ∧
      value (d p) + value (s p) + value (h p) + value (c p) ≤ magnitudeRat maxFinite/2) :
    let input := fun p => ((value (d p) + value (s p) + value (h p) + value (c p) : Rat) : ℝ)
    let result := fun p => (value (add (add (d p) (s p)).bits (add (h p) (c p)).bits).bits : ℝ)
    AEStronglyMeasurable input Transport.outgoingCosineMeasure →
    AEStronglyMeasurable result Transport.outgoingCosineMeasure →
    Integrable input Transport.outgoingCosineMeasure ∧
    Integrable result Transport.outgoingCosineMeasure ∧
    (∫ p, result p ∂Transport.outgoingCosineMeasure) ≤
      (1+(pow2 (-24) : ℝ))^2 * (∫ p, input p ∂Transport.outgoingCosineMeasure) +
        Real.pi * ((3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ)) := by
  intro input result hmInput hmResult
  have hsafe : ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      exponent (d p) < 255 ∧ exponent (s p) < 255 ∧
      exponent (h p) < 255 ∧ exponent (c p) < 255 ∧
      0 ≤ value (d p) + value (s p) ∧ 0 ≤ value (h p) + value (c p) ∧
      value (d p) + value (s p) < magnitudeRat maxFinite + pow2 103 ∧
      value (h p) + value (c p) < magnitudeRat maxFinite + pow2 103 ∧
      0 ≤ value (add (d p) (s p)).bits + value (add (h p) (c p)).bits ∧
      value (add (d p) (s p)).bits + value (add (h p) (c p)).bits <
        magnitudeRat maxFinite + pow2 103 := by
    filter_upwards [hpoint] with p hp
    obtain ⟨hd, hs, hh, hc, hl0, hr0, hbudget⟩ := hp
    exact ⟨hd, hs, hh, hc, hl0, hr0,
      add_reflected_material_sums_safe _ _ _ _ hd hs hh hc hl0 hr0 hbudget⟩
  have hinput : Integrable input Transport.outgoingCosineMeasure := by
    apply Integrable.of_bound hmInput (magnitudeRat maxFinite : ℝ)
    filter_upwards [hpoint] with p hp
    obtain ⟨_, _, _, _, hl0, hr0, hbudget⟩ := hp
    have hb : |value (d p) + value (s p) + value (h p) + value (c p)| ≤
        magnitudeRat maxFinite := by
      rw [abs_of_nonneg (by linarith)]
      linarith [magnitudeRat_nonneg maxFinite]
    simpa only [input, Real.norm_eq_abs, Rat.cast_abs] using (Rat.cast_le (K := ℝ)).2 hb
  have hresult : Integrable result Transport.outgoingCosineMeasure := by
    apply Integrable.of_bound hmResult (magnitudeRat maxFinite : ℝ)
    filter_upwards [hsafe] with p hp
    obtain ⟨hd, hs, hh, hc, hl0, hr0, hl, hr, ht0, ht⟩ := hp
    have hf := (add_reflected_material_upper _ _ _ _ hd hs hh hc hl0 hr0 hl hr ht0 ht).1
    simpa only [result, Real.norm_eq_abs, Rat.cast_abs] using
      (Rat.cast_le (K := ℝ)).2 (finite_abs_bound _ hf)
  exact ⟨hinput, hresult, reflected_material_accumulation_integral_upper d s h c hsafe hinput hresult⟩

/-- Measurable binary32 encodings give measurable decoded and accumulated
channel values. Nat encodings give each bit pattern a measurable singleton. -/
theorem reflected_material_channel_measurable
    (d s h c : (ℝ × ℝ) → Bits)
    (hd : Measurable (fun p => (d p).toNat)) (hs : Measurable (fun p => (s p).toNat))
    (hh : Measurable (fun p => (h p).toNat)) (hc : Measurable (fun p => (c p).toNat)) :
    Measurable (fun p => ((value (d p)+value (s p)+value (h p)+value (c p) : Rat) : ℝ)) ∧
    Measurable (fun p => (value (add (add (d p) (s p)).bits (add (h p) (c p)).bits).bits : ℝ)) := by
  let words := fun p => ((d p).toNat, (s p).toNat, (h p).toNat, (c p).toNat)
  have hw : Measurable words := hd.prodMk (hs.prodMk (hh.prodMk hc))
  let decoded : Nat × Nat × Nat × Nat → ℝ := fun w =>
    ((value (UInt32.ofNat w.1) + value (UInt32.ofNat w.2.1) +
      value (UInt32.ofNat w.2.2.1) + value (UInt32.ofNat w.2.2.2) : Rat) : ℝ)
  let accumulated : Nat × Nat × Nat × Nat → ℝ := fun w =>
    (value (add (add (UInt32.ofNat w.1) (UInt32.ofNat w.2.1)).bits
      (add (UInt32.ofNat w.2.2.1) (UInt32.ofNat w.2.2.2)).bits).bits : ℝ)
  constructor
  · simpa [decoded, words, Function.comp_def] using (measurable_of_countable decoded).comp hw
  · simpa [accumulated, words, Function.comp_def] using (measurable_of_countable accumulated).comp hw

/-- The guarded post-cast margin absorbs the final reflected addition
tree's integrated rounding bound. The supplied post-cast budget must cover
the inputs to that tree. -/
theorem guardedNativeScale_accumulation_reserve (up : Rat)
    (ideal precast cast accumulated : ℝ)
    (hl : 1/2 ≤ up) (hsingle : ideal ≤ 1)
    (hcert : up < 1 → ideal ≤ (up : ℝ))
    (hpre : precast ≤ (guardedNativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2)
    (hcast : cast ≤ (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ))
    (hacc : accumulated ≤ (1+(pow2 (-24) : ℝ))^2*cast +
      Real.pi*((3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ))) :
    accumulated ≤ 1 := by
  have hhead := guardedNativeScale_cast_headroom up ideal precast cast hl hsingle hcert hpre hcast
  have hu : (0 : ℝ) ≤ (1 + (pow2 (-24) : ℝ))^2 := sq_nonneg _
  have ha : (0 : ℝ) ≤ (3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ) := by unfold pow2; positivity
  have hn : (1+(pow2 (-24) : ℝ))^2*(1-1/4096) +
      4*((3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ)) ≤ 1 := by norm_num [pow2]
  linarith only [hacc, hn, mul_le_mul_of_nonneg_left hhead hu,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha]

/-- Reflection takes the final addition tree and transmission passes through
separately. Their summed outgoing energy fits the guarded reserve when the
post-cast budget covers both paths. The transmission term can also be the
mass of the matched-index atom. -/
theorem guardedNativeScale_split_accumulation_reserve (up : Rat)
    (ideal precast reflected transmitted accumulatedReflection : ℝ)
    (hl : 1/2 ≤ up) (hsingle : ideal ≤ 1)
    (hcert : up < 1 → ideal ≤ (up : ℝ))
    (hpre : precast ≤ (guardedNativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2)
    (hcast : reflected + transmitted ≤
      (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ))
    (ht : 0 ≤ transmitted)
    (hacc : accumulatedReflection ≤ (1+(pow2 (-24) : ℝ))^2*reflected +
      Real.pi*((3+2*(pow2 (-24) : ℝ))*(pow2 (-150) : ℝ))) :
    accumulatedReflection + transmitted ≤ 1 := by
  have hu : (0 : ℝ) ≤ (pow2 (-24) : ℝ) := by unfold pow2; positivity
  have hfactor : (1 : ℝ) ≤ (1+(pow2 (-24) : ℝ))^2 := by nlinarith [sq_nonneg (pow2 (-24) : ℝ)]
  have htrans := mul_le_mul_of_nonneg_right hfactor ht
  apply guardedNativeScale_accumulation_reserve up ideal precast (reflected + transmitted)
    _ hl hsingle hcert hpre hcast
  linarith only [hacc, htrans]

end MtlxSpec.AlbedoTableCert
