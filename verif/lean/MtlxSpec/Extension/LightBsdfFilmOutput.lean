import MtlxSpec.Extension.LightBsdfFilmTransport

/-! EXT-SUPPORT: EXT-004 — sampled wavelengths and linear camera output. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_kernel.h. Build a scattering weight for a bounded
lobe even if the PDF interval touches zero. The zero-device-PDF branch
records a terminated path with the full possible weight as its radius. -/
def boundedWeight (a pdf : B) : B :=
  if pdf.v ≤ 0 then ⟨0,1⟩ else a.ratio pdf

theorem boundedWeight_ok {a pdf : B} {A P : ℝ} (ha : a.covers A)
    (hp : pdf.covers P) (hn : 0 ≤ A) (hb : A ≤ P) :
    (boundedWeight a pdf).covers (A/P) := by
  have h : |A/P| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hn (hn.trans hb))]
    rcases (hn.trans hb).eq_or_lt with h|h
    · rw [← h]; simp
    exact (div_le_iff₀ h).mpr (by simpa)
  unfold boundedWeight
  split
  · simpa [B.covers] using h
  next ne =>
    apply ratio_covers ha hp (lt_of_not_ge ne).ne' h
    by_cases hz : P = 0
    · have : A = 0 := by linarith
      simp [this]
    exact (div_mul_cancel₀ _ hz).symm

/-- SPEC: LightRT spectral_pt/main.c write_ppm and write_exr.
A single sampled lane updates XYZ and its selected band. -/
def output32 (p : Primary) (m : Fuse) (f : Bool) (mode : DeviceMode)
    (x y z band cx cy cz l e : B) (n : ℕ) :=
  let X := deposit mode x band l cx
  let Y := deposit mode y band l cy
  let Z := deposit mode z band l cz
  (linearRGB p m f X.1 Y.1 Z.1 e n, sampleMean X.2 n)

theorem camera_path (p : Primary) (m : Fuse) (f : Bool) (mode : DeviceMode)
    {x y z band cx cy cz e t mis env medium : B} {X Y Z S U V W E T M L K : ℝ}
    {xs : List (Flight B)} {ys : List (Flight ℝ)} {n : ℕ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hs : band.covers S)
    (hu : cx.covers U) (hv : cy.covers V) (hw : cz.covers W) (he : e.covers E)
    (ht : t.covers T) (hp : 0 ≤ T) (h : List.Forall₂ Flight.valid xs ys)
    (hm : mis.covers M) (hl : env.covers L) (hk : medium.covers K) (hn : 0 < n) :
    let l := miss32 mis (xs.foldl fly t) env medium
    let out := output32 p m f mode x y z band cx cy cz l e n
    let r := max 0 (M * ys.foldl flyReal T * L * K)
    let k := coefficients p
    out.1.covers ((k.1*(r*U*100+X)+k.2.1*(r*V*100+Y)+k.2.2*(r*W*100+Z))/n/yIntegral*E) ∧
      out.2.covers ((S+r*100/5)/n) := by
  have hr := ((hm.mul (flight_chain h ht hp)).mul hl).mul hk
  obtain ⟨a,b⟩ := deposit_ok hx hs hr hu mode
  exact ⟨linearRGB_ok p m f a (deposit_ok hy hs hr hv mode).1
    (deposit_ok hz hs hr hw mode).1 he hn,mean_ok b hn⟩

theorem scattering_flight {a pdf b c d : B} {A P H C D : ℝ} {k : ℕ}
    (ha : a.covers A) (hp : pdf.covers P) (hn : 0 ≤ A) (hb : A ≤ P)
    (h : b.covers H) (hc : c.covers C) (hd : d.covers D) (hk : k < 16777216) :
    Flight.valid ⟨boundedWeight a pdf,b,c,d,k⟩ ⟨A/P,H,C,D,k⟩ :=
  ⟨boundedWeight_ok ha hp hn hb,div_nonneg hn (hn.trans hb),h,hc,hd,rfl,hk⟩

open MtlxSpec.Binary32

/-- SPEC: LightRT spt_kernel.h. Draw k from the high 24 bits. The
offset is j/4 for spectral packets or j/3 for three active lanes. -/
def packetPhase (k j lanes : ℕ) :=
  round32 (round32 ((k:ℚ)/16777216) + round32 ((j:ℚ)/lanes))

def sampleArg (k j lanes : ℕ) (fused : Bool) :=
  let u := round32 (Int.fract (packetPhase k j lanes))
  380 + if fused then 400*u else round32 (400*u)

def sampleNm (k j lanes : ℕ) (fused : Bool) := round32 (sampleArg k j lanes fused)

def idealNm (k j lanes : ℕ) :=
  380 + 400 * Int.fract ((k:ℚ)/16777216 + (j:ℚ)/lanes)

private theorem sampleArg_bounds (k j lanes : ℕ) (f : Bool) :
    380 ≤ sampleArg k j lanes f ∧ sampleArg k j lanes f ≤ 780 := by
  let x := Int.fract (packetPhase k j lanes)
  have hu : 0 ≤ round32 x ∧ round32 x ≤ 1 :=
    roundRat_unit_interval x (Int.fract_nonneg _) (Int.fract_lt_one _).le
  have hl : 0 ≤ 400*round32 x := by linarith [hu.1]
  have hh : 400*round32 x ≤ 400 := by linarith [hu.2]
  have hm : round32 (400*round32 x) ≤ 400 := by
    rcases hl.eq_or_lt with h|h
    · rw [← h]; decide +kernel
    have he : magnitudeRat 0x43c80000 = 400 := by decide +kernel
    change value (roundRat (400*round32 x)).bits ≤ 400
    rw [roundRat_value_positive _ h (by
      rw [← abs_of_pos h]
      apply lt_maxMag
      rw [abs_of_pos h]; linarith)]
    exact (nearestMagnitude_le_representable _ hl _ (by decide)
      (hh.trans he.ge)).trans he.le
  have hn := round32_nonneg hl (by linarith)
  change 380 ≤ 380 + (if f then 400*round32 x else round32 (400*round32 x)) ∧
    380 + (if f then 400*round32 x else round32 (400*round32 x)) ≤ 780
  split <;> constructor <;> linarith

theorem sampled_range (k j lanes : ℕ) (f : Bool) :
    ∃ m, sampleNm k j lanes f = magnitudeRat m ∧
      380 ≤ magnitudeRat m ∧ magnitudeRat m ≤ 780 := by
  let a := sampleArg k j lanes f
  obtain ⟨hl,hh⟩ : 380 ≤ a ∧ a ≤ 780 := sampleArg_bounds _ _ _ _
  have pos : 0 < a := by linarith
  refine ⟨nearestMagnitude a,roundRat_value_positive a pos ?_ false,?_,?_⟩
  · rw [← abs_of_pos pos]
    apply lt_maxMag
    rw [abs_of_pos pos]; linarith
  · have h := nearestMagnitude_nearest a pos.le 0x43be0000 (by decide)
    rw [show magnitudeRat 0x43be0000 = 380 by decide +kernel,
      abs_of_nonpos (sub_nonpos.mpr hl)] at h
    linarith [(abs_le.mp h).1]
  · have he : magnitudeRat 0x44430000 = 780 := by decide +kernel
    exact (nearestMagnitude_le_representable a pos.le _ (by decide)
      (hh.trans he.ge)).trans he.le

/-- The computed band always contains the rounded sample, including
the upper endpoint. No prepared wavelength or membership premise. -/
theorem sampled_band (k j lanes : ℕ) (f : Bool) :
    let w := sampleNm k j lanes f
    let b := bandIndex w
    b < 80 ∧ 380+5*(b:ℚ) ≤ w ∧
      (w < 380+5*((b:ℚ)+1) ∨ (w = 780 ∧ b = 79)) := by
  obtain ⟨m,he,hl,hh⟩ := sampled_range k j lanes f
  rw [he]
  rcases hh.eq_or_lt with h|h
  · rw [h]
    decide +kernel
  let b := ⌊(magnitudeRat m-380)/5⌋₊
  obtain ⟨a,c⟩ := (Nat.floor_eq_iff (show 0 ≤ (magnitudeRat m-380)/5 by linarith)).mp
    (show ⌊(magnitudeRat m-380)/5⌋₊ = b from rfl)
  have hb : b < 80 := by exact_mod_cast (show (b:ℚ) < 80 by linarith)
  have lo : 380+5*(b:ℚ) ≤ magnitudeRat m := by linarith
  have hi : magnitudeRat m < 380+5*((b:ℚ)+1) := by linarith
  dsimp only
  rw [band_exact m b hb lo hi]
  exact ⟨hb,lo,Or.inl hi⟩

private theorem round_margin {x lim err : ℚ} (h : |x| ≤ lim) (hl : lim ≤ 1000)
    (he : u32q*lim + eta32q ≤ err) : |round32 x-x| ≤ err :=
  (round32_error x (lt_maxMag (h.trans hl))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h u32q_nonneg) (le_refl _)).trans he)

/-- For either packet size, matching wrap counts give a uniform
0.0002 nm bound. A wrap mismatch is accounted for as a whole turn. -/
theorem sample_error (k j lanes : ℕ) (hk : k < 16777216) (hj : j < lanes) (f : Bool) :
    let x := (k:ℚ)/16777216 + (j:ℚ)/lanes
    let turns : ℚ := (⌊packetPhase k j lanes⌋ : ℤ) - (⌊x⌋ : ℤ)
    |sampleNm k j lanes f - idealNm k j lanes + 400*turns| ≤ 1/5000 := by
  intro x turns
  let t := (j:ℚ)/lanes
  let u := (k:ℚ)/16777216
  let y := packetPhase k j lanes
  let z := Int.fract y
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < lanes by omega))).mpr
    (by exact_mod_cast hj.le)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hk.le)
  have a : |round32 t-t| ≤ 1/16000000 :=
    round_margin (lim := 1) (by rw [abs_of_nonneg ht]; exact ht') (by norm_num) (by decide +kernel)
  have b : |y-(u+round32 t)| ≤ 1/8000000 := by
    have he : y = round32 (u+round32 t) := by
      unfold y packetPhase
      rw [Radix.draw_exact k hk.le]
    rw [he]
    have h := roundRat_unit_interval t ht ht' false
    change 0 ≤ round32 t ∧ round32 t ≤ 1 at h
    apply round_margin (lim := 2) _ (by norm_num) (by decide +kernel)
    rw [abs_of_nonneg (add_nonneg hu h.1)]
    linarith [h.2]
  have hz : 0 ≤ z := Int.fract_nonneg _
  have hz' : z ≤ 1 := (Int.fract_lt_one _).le
  have c : |round32 z-z| ≤ 1/16000000 :=
    round_margin (lim := 1) (by rw [abs_of_nonneg hz]; exact hz') (by norm_num) (by decide +kernel)
  have d : |sampleArg k j lanes f - (380+400*round32 z)| ≤ 1/40000 := by
    have h : 0 ≤ round32 z ∧ round32 z ≤ 1 := roundRat_unit_interval z hz hz'
    change |380+(if f then 400*round32 z else round32 (400*round32 z)) - _| ≤ _
    split
    · norm_num
    rw [add_sub_add_left_eq_sub]
    apply round_margin (lim := 400) _ (by norm_num) (by decide +kernel)
    rw [abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  have e : |sampleNm k j lanes f-sampleArg k j lanes f| ≤ 1/20000 := by
    obtain ⟨hl,hh⟩ := sampleArg_bounds k j lanes f
    exact round_margin (lim := 780) (by rw [abs_of_nonneg (by linarith)]; exact hh)
      (by norm_num) (by decide +kernel)
  have he : idealNm k j lanes = 380+400*(z-y+(u+t)+turns) := by
    change 380+400*Int.fract (u+t) = 380+400*(Int.fract y-y+(u+t)+
      ((⌊y⌋:ℚ)-(⌊u+t⌋:ℚ)))
    simp only [Int.fract]
    ring
  rw [he]
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  obtain ⟨c1,c2⟩ := abs_le.mp c
  obtain ⟨d1,d2⟩ := abs_le.mp d
  obtain ⟨e1,e2⟩ := abs_le.mp e
  apply abs_le.mpr
  constructor <;> linarith only [a1,a2,b1,b2,c1,c2,d1,d2,e1,e2]

/-- A rounded sum can wrap to zero while the ideal third is still
below one. This is a discontinuity for nonperiodic spectral data. -/
theorem third_wrap :
    idealNm 11184810 1 3 > 779 ∧ sampleNm 11184810 1 3 false = 380 ∧
      bandIndex (sampleNm 11184810 1 3 false) = 0 := by
  decide +kernel

/-- SPEC: LightRT spt_kernel.h. With the four-lane offsets the
last draw before a wrap cannot be closer than one grid step. -/
theorem four_lane_wrap (k j : ℕ) (hk : k < 16777216) (hj : j < 4) :
    ⌊packetPhase k j 4⌋ = ⌊(k:ℚ)/16777216 + (j:ℚ)/4⌋ := by
  have he : round32 ((j:ℚ)/4) = (j:ℚ)/4 := by
    interval_cases j <;> decide +kernel
  unfold packetPhase
  push_cast
  rw [Radix.draw_exact k hk.le,he]
  let x := (k:ℚ)/16777216 + (j:ℚ)/4
  change ⌊round32 x⌋ = ⌊x⌋
  by_cases h : x < 1
  · have ha : k + j*4194304 ≤ 16777216 := by
      unfold x at h
      exact_mod_cast (show (k:ℚ)+j*4194304 ≤ 16777216 by linarith)
    have hx : x = ((k+j*4194304:ℕ):ℚ)/16777216 := by unfold x; push_cast; ring
    rw [hx,Radix.draw_exact _ ha]
  · have hj' : (j:ℚ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
    have hk' : (k:ℚ) < 16777216 := by exact_mod_cast hk
    have hu : x < 7/4 := by unfold x; linarith
    have pos : 0 < x := by linarith
    have hn := nearestMagnitude_nearest x pos.le 0x3f800000 (by decide)
    rw [show magnitudeRat 0x3f800000 = 1 by decide +kernel,
      abs_of_nonpos (by linarith : 1-x ≤ 0)] at hn
    have hm : round32 x = magnitudeRat (nearestMagnitude x) := by
      apply roundRat_value_positive x pos
      rw [← abs_of_pos pos]
      apply lt_maxMag
      rw [abs_of_pos pos]; linarith
    have hr : |round32 x-x| ≤ 1/100 :=
      round_margin (lim := 2) (by rw [abs_of_pos pos]; linarith) (by norm_num) (by decide +kernel)
    have low : 1 ≤ round32 x := by linarith [(abs_le.mp hn).1]
    have high : round32 x < 2 := by linarith [(abs_le.mp hr).2]
    have eq : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    rw [eq]
    exact Int.floor_eq_iff.mpr (by norm_num; exact ⟨low,high⟩)

theorem four_lane_error (k j : ℕ) (hk : k < 16777216) (hj : j < 4) (f : Bool) :
    |sampleNm k j 4 f - idealNm k j 4| ≤ 1/5000 := by
  have h := sample_error k j 4 hk hj f
  dsimp only at h
  push_cast at h
  rw [four_lane_wrap k j hk hj] at h
  simpa using h

/-- SPEC: LightRT spt_start_path. Initial throughput of an active lane. -/
def initialLane (lb : Bool) := if lb then literal (4/3) else point 1

theorem initialLane_ok (lb : Bool) :
    (initialLane lb).covers (if lb then 4/3 else 1) := by
  cases lb
  · norm_num [initialLane,point,B.covers]
  · simpa [initialLane] using literal_ok (4/3)

/-- A continuous film lobe can supply a camera_path flight directly,
without an assumed enclosure for its final weight or a PDF floor. -/
theorem film_flight {a b c d e pdf u v w : B} {A H C D E P U V W : ℝ}
    {k : ℕ} (ha : a.covers A) (hb : b.covers H) (hc : c.covers C)
    (hd : d.covers D) (he : e.covers E) (hp : pdf.covers P)
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W)
    (hk : k < 16777216) (recip fused : Bool) :
    let F := if recip then H*(C+D)+A+E else H*(C+D+E)+A
    0 ≤ F → F ≤ P →
    Flight.valid ⟨boundedWeight (finish32 a b c d e recip fused) pdf,u,v,w,k⟩
      ⟨F/P,U,V,W,k⟩ := by
  intro F hn hl
  exact scattering_flight (finish32_ok ha hb hc hd he recip fused) hp hn hl hu hv hw hk

end MtlxSpec.Extension.LightBsdfFilm.F32
