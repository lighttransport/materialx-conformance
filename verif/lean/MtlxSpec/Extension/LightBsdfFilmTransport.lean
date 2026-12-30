import MtlxSpec.Extension.LightBsdfFilmRoulette

/-! EXT-SUPPORT: EXT-004 — corrected roulette and spectral camera path output. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_kernel.h spt_roulette. A killed lane contributes
zero, and a survivor uses the exact probability of its 24-bit draw. -/
def gridLane (a b c d : B) (k : ℕ) :=
  let q := packetQ a b c d
  rouletteBound a (observed q (gridQ q.v)) (k/16777216 : ℚ)

theorem gridLane_value (a b c d : B) (k : ℕ) :
    let q := packetQ a b c d
    (gridLane a b c d k).v = if (k:ℚ)/16777216 < q.v then
      round32 (a.v/gridQ q.v) else 0 := by
  intro q
  have hv : ∀ (t p : B) (u : ℚ), (rouletteBound t p u).v = rouletteValue t p u := by
    intro t p u
    unfold rouletteBound
    dsimp only
    split_ifs <;> rfl
  unfold gridLane
  rw [hv]
  simp only [rouletteValue,observed,gridQ_same,B.divide,rnd,q]

theorem gridLane_ok {a b c d : B} {A H C D : ℝ}
    (ha : a.covers A) (hb : b.covers H) (hc : c.covers C) (hd : d.covers D)
    (hA : 0 ≤ A) (k : ℕ) :
    let Q := packetReal A H C D
    (gridLane a b c d k).covers (if (k:ℝ)/16777216 < Q then A/Q else 0) := by
  have h := rouletteBound_ok ha
    (observed_ok (packetQ_ok ha hb hc hd) (gridQ (packetQ a b c d).v))
    (show 0 ≤ (k:ℚ)/16777216 by positivity) hA
    (min_le_min (((le_max_right 0 A).trans (le_max_left _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _))) le_rfl)
  push_cast at h
  exact h

/-- One tracked lane and the three partner throughputs after scattering.
The partner enclosures allow their maxima to change order. -/
structure Flight (α : Type) where
  weight : α
  b : α
  c : α
  d : α
  draw : ℕ

def Flight.valid (x : Flight B) (y : Flight ℝ) :=
  x.weight.covers y.weight ∧ 0 ≤ y.weight ∧ x.b.covers y.b ∧
    x.c.covers y.c ∧ x.d.covers y.d ∧ x.draw = y.draw ∧ y.draw < 16777216

def fly (t : B) (x : Flight B) :=
  gridLane (t.mul x.weight) x.b x.c x.d x.draw

noncomputable def flyReal (T : ℝ) (y : Flight ℝ) :=
  let a := T*y.weight
  let q := packetReal a y.b y.c y.d
  if (y.draw:ℝ)/16777216 < q then a/q else 0

theorem fly_ok {x : Flight B} {y : Flight ℝ} (h : x.valid y)
    {t : B} {T : ℝ} (ht : t.covers T) (hp : 0 ≤ T) :
    (fly t x).covers (flyReal T y) ∧ 0 ≤ flyReal T y := by
  obtain ⟨hw,hw0,hb,hc,hd,hk,_⟩ := h
  have ha := mul_nonneg hp hw0
  constructor
  · unfold fly
    rw [hk]
    exact gridLane_ok (ht.mul hw) hb hc hd ha _
  · unfold flyReal
    dsimp only
    split
    next hq => exact div_nonneg ha ((show (0:ℝ) ≤ y.draw/16777216 by positivity).trans hq.le)
    exact le_rfl

/-- A sequence of roulette events may have different decisions on
the two sides. A dead path has zero remaining throughput. -/
theorem flight_chain {xs : List (Flight B)} {ys : List (Flight ℝ)}
    (h : List.Forall₂ Flight.valid xs ys) {t : B} {T : ℝ}
    (ht : t.covers T) (hp : 0 ≤ T) :
    (xs.foldl fly t).covers (ys.foldl flyReal T) := by
  induction h generalizing t T with
  | nil => exact ht
  | cons h _ ih =>
    obtain ⟨ha,hb⟩ := fly_ok h ht hp
    exact ih ha hb

theorem chain_replay :
    let z := point 0
    let x : Flight B := ⟨point (3/2^25),z,z,z,1⟩
    let y : Flight B := ⟨point (1/2),z,z,point (3/4),0⟩
    (fly (point 1) x).v = 3/4 ∧ ([x,y].foldl fly (point 1)).v = 1/2 ∧
      ([{x with draw := 2},y].foldl fly (point 1)).v = 0 := by
  decide +kernel

/-- SPEC: LightRT spt_kernel.h spt_accum. For wavelengths ≥ 380,
truncation is floor. The closed upper endpoint belongs to the last band. -/
def bandIndex (w : ℚ) : ℕ := if w = 780 then 79 else ⌊round32 (round32 (w-380)/5)⌋₊

open MtlxSpec.Binary32 in
theorem wavelength_grid (m : ℕ) (hl : 380 ≤ magnitudeRat m) (hu : magnitudeRat m ≤ 780) :
    ∃ k : ℕ, k < 16777216 ∧ magnitudeRat m-380 = (k:ℚ)/32768 := by
  obtain ⟨i,hi⟩ := Radix.grid m 15 (by decide) (by
    exact le_trans (by decide +kernel) hl)
  norm_num at hi
  have hlo : (12451840:ℚ) ≤ i := by linarith
  have hhi : (i:ℚ) ≤ 25559040 := by linarith
  have hl' : 12451840 ≤ i := by exact_mod_cast hlo
  have hu' : i ≤ 25559040 := by exact_mod_cast hhi
  refine ⟨(i-12451840).toNat, by omega, ?_⟩
  have he : (((i-12451840).toNat:ℕ):ℚ) = (i:ℚ)-12451840 := by
    exact_mod_cast (show ((i-12451840).toNat:ℤ) = i-12451840 by omega)
  rw [he]
  linarith

private theorem grid_band (k b : ℕ) (hb : b < 80)
    (hl : (b:ℚ) ≤ (k:ℚ)/163840) (hu : (k:ℚ)/163840 < (b:ℚ)+1) :
    ⌊round32 ((k:ℚ)/163840)⌋₊ = b := by
  have hb' : (b:ℚ) < 80 := by exact_mod_cast hb
  have hm : |(k:ℚ)/163840| ≤ 81 := by rw [abs_of_nonneg (by positivity)]; linarith
  have he : |round32 ((k:ℚ)/163840)-(k:ℚ)/163840| < 1/163840 := by
    apply lt_of_le_of_lt (round32_error _ (lt_maxMag (by linarith)))
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hm u32q_nonneg) (le_refl eta32q)) (by decide +kernel)
  have hl' : b*163840 ≤ k := by exact_mod_cast (show (b:ℚ)*163840 ≤ k by linarith)
  have hu' : k < (b+1)*163840 := by exact_mod_cast (show (k:ℚ) < (b+1)*163840 by linarith)
  have hu2 : (k:ℚ)+1 ≤ (b+1)*163840 := by
    exact_mod_cast (show k+1 ≤ (b+1)*163840 by omega)
  have lo : (b:ℚ) ≤ round32 ((k:ℚ)/163840) := by
    rcases hl'.eq_or_lt with h|h
    · rw [← h]
      push_cast
      rw [mul_div_cancel_right₀ _ (by norm_num),Radix.small_nat_exact b (by omega)]
    have hh : (b:ℚ)*163840+1 ≤ k := by exact_mod_cast (show b*163840+1 ≤ k from Nat.succ_le_of_lt h)
    linarith [(abs_lt.mp he).1]
  exact (Nat.floor_eq_iff (by exact le_trans (Nat.cast_nonneg b) lo)).mpr
    ⟨lo,by linarith [(abs_lt.mp he).2]⟩

open MtlxSpec.Binary32 in
theorem band_exact (m b : ℕ) (hb : b < 80)
    (hl : 380+5*(b:ℚ) ≤ magnitudeRat m)
    (hu : magnitudeRat m < 380+5*((b:ℚ)+1)) :
    bandIndex (magnitudeRat m) = b := by
  have hb' : (b:ℚ) ≤ 79 := by exact_mod_cast (show b ≤ 79 by omega)
  obtain ⟨k,hk,he⟩ := wavelength_grid m (by linarith [Nat.cast_nonneg (α := ℚ) b]) (by linarith)
  have h780 : magnitudeRat m ≠ 780 := by linarith
  unfold bandIndex
  rw [ite_eq_right h780]
  rw [he,Radix.offset_exact k hk,show (k:ℚ)/32768/5 = (k:ℚ)/163840 by ring]
  exact grid_band k b hb (by linarith) (by linarith)

theorem band_upper_edge :
    let u := (16777215:ℚ)/16777216
    let w := round32 (380+round32 (400*u))
    380+400*u < 780 ∧ w = 780 ∧ ⌊round32 (round32 (w-380)/5)⌋₊ = 80 ∧ bandIndex w = 79 ∧ bandIndex (780-1/16384) = 79 := by
  decide +kernel

/-- SPEC: LightRT spectral_pt/main.c write_exr and write_ppm. -/
def sampleMean (s : B) (n : ℕ) := s.divide (point n)

theorem mean_ok {s : B} {x : ℝ} (h : s.covers x) {n : ℕ} (hn : 0 < n) :
    (sampleMean s n).covers (x/n) := by
  apply h.divide
  · simp [B.covers,point]
  · simpa [point]

def literal (q : ℚ) := rnd q 0
theorem literal_ok (q : ℚ) : (literal q).covers q := by
  apply rnd_covers
  simp

def yIntegral : ℚ := 106856639/1000000

def channel (s exposure : B) (n : ℕ) :=
  ((sampleMean s n).divide (literal yIntegral)).mul exposure

theorem channel_ok {s exposure : B} {x e : ℝ} (h : s.covers x)
    (he : exposure.covers e) {n : ℕ} (hn : 0 < n) :
    (channel s exposure n).covers (x/n/yIntegral*e) :=
  ((mean_ok h hn).divide (literal_ok _) (by decide +kernel)).mul he

inductive Primary where
  | red | green | blue

/-- SPEC: LightRT spectral_pt/main.c write_ppm, before to8. -/
def coefficients : Primary → ℚ × ℚ × ℚ
  | .red => (32404542/10000000,-15371385/10000000,-4985314/10000000)
  | .green => (-9692660/10000000,18760108/10000000,415560/10000000)
  | .blue => (556434/10000000,-2040259/10000000,10572252/10000000)

def linearRGB (p : Primary) (m : Fuse) (f : Bool) (x y z exposure : B) (n : ℕ) :=
  let k := coefficients p
  (literal k.2.2).mac (channel z exposure n)
    (dot32 m (literal k.1) (channel x exposure n) (literal k.2.1) (channel y exposure n)) f

theorem linearRGB_ok (p : Primary) (m : Fuse) (f : Bool)
    {x y z exposure : B} {X Y Z E : ℝ} (hx : x.covers X) (hy : y.covers Y)
    (hz : z.covers Z) (he : exposure.covers E) {n : ℕ} (hn : 0 < n) :
    let k := coefficients p
    (linearRGB p m f x y z exposure n).covers
      ((k.1*X+k.2.1*Y+k.2.2*Z)/n/yIntegral*E) := by
  intro k
  convert (literal_ok k.2.2).mac (channel_ok hz he hn)
    (dot32_ok (literal_ok k.1) (channel_ok hx he hn)
      (literal_ok k.2.1) (channel_ok hy he hn) m) f using 1
  all_goals first | rfl | ring

theorem output_replay :
    let rgb := fun p => (linearRGB p .separate false (point 12) (point 6) (point 3) (point 2) 3).v
    rgb .red = 737069/4194304 ∧ rgb .green = -3355629/2147483648 ∧
      rgb .blue = 2189923/134217728 ∧ (sampleMean (point 10) 3).v = 13981013/4194304 := by
  decide +kernel

private theorem unit_err {x : ℚ} (h : |x| ≤ 1) :
    |round32 x-x| ≤ u32q+eta32q := by
  apply le_trans (round32_error _ (lt_maxMag (by linarith)))
  nlinarith [u32q_nonneg]

/-- Matched surviving paths. The divisor is the actual grid probability.
Each multiplication error is amplified by at most two before division rounds. -/
theorem scatter_step (t T w q : ℚ) (hq : 1/2 ≤ q) (hw : |w| ≤ q)
    (hp : |t*w| ≤ 1) (hd : |round32 (t*w)/q| ≤ 1) :
    |round32 (round32 (t*w)/q)-T*w/q| ≤ |t-T|+3*(u32q+eta32q) := by
  have pos : 0 < q := by linarith
  have h := unit_err hp
  have a : |round32 (t*w)/q - t*w/q| ≤ 2*(u32q+eta32q) := by
    rw [← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    nlinarith [abs_nonneg (round32 (t*w)-t*w)]
  have b : |t*w/q-T*w/q| ≤ |t-T| := by
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos pos,div_le_iff₀ pos]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  refine le_trans (abs_sub_le _ (round32 (t*w)/q) _) ?_
  linarith [unit_err hd,abs_sub_le (round32 (t*w)/q) (t*w/q) (T*w/q)]

theorem scatter_path (t T w q : ℕ → ℚ) (n : ℕ)
    (steps : ∀ i < n, 1/2 ≤ q i ∧ |w i| ≤ q i ∧ |t i*w i| ≤ 1 ∧
      |round32 (t i*w i)/q i| ≤ 1 ∧ t (i+1) = round32 (round32 (t i*w i)/q i) ∧
      T (i+1) = T i*w i/q i) :
    |t n-T n| ≤ |t 0-T 0|+n*(3*(u32q+eta32q)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f⟩ := steps n (by omega)
    specialize ih (fun i hi => steps i (by omega))
    rw [e,f,Nat.cast_succ]
    linarith [scatter_step (t n) (T n) _ _ a b c d]

theorem scatter_budget : (4096:ℚ)*(3*(u32q+eta32q)) < 733/1000000 := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
