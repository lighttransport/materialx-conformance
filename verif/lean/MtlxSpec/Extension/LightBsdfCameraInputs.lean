import MtlxSpec.Extension.LightBsdfFilmAmplification

/-! EXT-SUPPORT: EXT-004 — camera certificates from supplied numeric scene data. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_kernel.h spt_cmf. Use the last interpolation
cell when the rounded sample reaches the closed endpoint. -/
def cmfIndex (w : ℚ) := if w = 780 then 79 else ⌊round32 (round32 (w-380)/5)⌋₊

theorem cmf_index (m : ℕ) (hl : 380 ≤ magnitudeRat m) (hu : magnitudeRat m ≤ 780) :
    let w := magnitudeRat m
    let i := cmfIndex w
    i < 80 ∧ 380+5*(i:ℚ) ≤ w ∧ w ≤ 380+5*((i:ℚ)+1) := by
  rcases hu.eq_or_lt with h|h
  · rw [h]; decide +kernel
  let i := ⌊(magnitudeRat m-380)/5⌋₊
  obtain ⟨a,b⟩ := (Nat.floor_eq_iff (show 0 ≤ (magnitudeRat m-380)/5 by linarith)).mp
    (show ⌊(magnitudeRat m-380)/5⌋₊ = i from rfl)
  have hi : i < 80 := by exact_mod_cast (show (i:ℚ) < 80 by linarith)
  have lo : 380+5*(i:ℚ) ≤ magnitudeRat m := by linarith
  have up : magnitudeRat m < 380+5*((i:ℚ)+1) := by linarith
  change bandIndex (magnitudeRat m) < 80 ∧ _
  simp only [show cmfIndex (magnitudeRat m) = i from band_exact m i hi lo up,
    band_exact m i hi lo up]
  exact ⟨hi,lo,up.le⟩

/-- SPEC: LightRT spt_kernel.h spt_cmf. Model the separate binary32
operations for one table component. -/
def cmfValue (table : ℕ → ℚ) (w : ℚ) :=
  let i := cmfIndex w
  let t := if w = 780 then point 1 else
    (((point w).sub (point 380)).divide (point 5)).sub (point i)
  cmfCell (literal (table i)) (literal (table (i+1))) t

def cmfExact (table : ℕ → ℚ) (w : ℚ) :=
  let i := cmfIndex w
  let t := (w-380)/5-i
  table i*(1-t)+table (i+1)*t

theorem cmfValue_ok (table : ℕ → ℚ) (w : ℚ) :
    (cmfValue table w).covers (cmfExact table w) := by
  let i := cmfIndex w
  have ht : (if w = 780 then point 1 else
      (((point w).sub (point 380)).divide (point 5)).sub (point i)).covers
      (((w:ℝ)-380)/5-i) := by
    split
    next h =>
      subst w
      have ix : cmfIndex 780 = 79 := by decide +kernel
      norm_num [i,ix,point,B.covers]
    · simpa using (((point_covers w).sub (point_covers 380)).divide
        (point_covers 5) (by norm_num [point])).sub (point_covers i)
  simpa only [cmfValue,cmfExact,i,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using
    cmfCell_ok (literal_ok (table i)) (literal_ok (table (i+1))) ht

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. The exact and
observed inputs may differ. The certificate computes each radius. -/
structure Input where
  ref : ℚ
  device : ℚ

def Input.bound (a : Input) := observed (point a.ref) a.device
theorem Input.ok (a : Input) : a.bound.covers a.ref :=
  observed_ok (point_covers _) _

structure Optical where
  coat : Input
  through : Input
  spec : Input
  glass : Input
  cosine : Input
  pdf : Input
  reciprocal : Bool
  fused : Bool

def Optical.value (a : Optical) :=
  let main := a.spec.ref + a.glass.ref
  if a.reciprocal then a.through.ref*main + a.coat.ref + a.cosine.ref
  else a.through.ref*(main+a.cosine.ref) + a.coat.ref

def Optical.weight (a : Optical) := a.value/a.pdf.ref
def Optical.valid (a : Optical) := 0 ≤ a.value ∧ 0 ≤ a.pdf.ref ∧ (a.pdf.ref = 0 → a.value = 0)

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Use the exact rational
reference ratio as the gain cap, including for amplifying events. -/
def Optical.bound (a : Optical) :=
  gainWeight (finish32 a.coat.bound a.through.bound a.spec.bound a.glass.bound
    a.cosine.bound a.reciprocal a.fused) a.pdf.bound a.weight

theorem Optical.ok (a : Optical) (h : a.valid) :
    a.bound.covers a.weight ∧ 0 ≤ (a.weight:ℝ) := by
  obtain ⟨hn,hp,hz⟩ := h
  have hw : 0 ≤ (a.weight:ℝ) := by exact_mod_cast div_nonneg hn hp
  have hb : a.value ≤ a.weight*a.pdf.ref := by
    by_cases p : a.pdf.ref = 0
    · rw [hz p,p,mul_zero]
    exact (div_mul_cancel₀ _ p).symm.le
  have hv : (finish32 a.coat.bound a.through.bound a.spec.bound a.glass.bound
      a.cosine.bound a.reciprocal a.fused).covers (a.value:ℝ) := by
    unfold value
    simp only [apply_ite Rat.cast]
    push_cast
    exact finish32_ok a.coat.ok a.through.ok a.spec.ok a.glass.ok a.cosine.ok _ _
  refine ⟨?_,hw⟩
  change a.bound.covers ((a.value/a.pdf.ref:ℚ):ℝ)
  rw [Rat.cast_div]
  exact gainWeight_ok hv a.pdf.ok (by exact_mod_cast hn) (by exact_mod_cast hp)
    hw (by exact_mod_cast hb)

structure CameraStep where
  lane : Fin 4 → Optical
  prior : Fin 4 → Input
  draw : Fin 16777216

def CameraStep.device (a : CameraStep) : Flight B :=
  let partner := fun j => (a.prior j).bound.mul (a.lane j).bound
  ⟨(a.lane 0).bound, partner 1, partner 2, partner 3, a.draw⟩

noncomputable def CameraStep.reference (a : CameraStep) : Flight ℝ :=
  let partner := fun j => ((a.prior j).ref:ℝ)*(a.lane j).weight
  ⟨(a.lane 0).weight, partner 1, partner 2, partner 3, a.draw⟩

theorem CameraStep.ok (a : CameraStep) (h : ∀ j, (a.lane j).valid) :
    Flight.valid a.device a.reference := by
  have partner := fun j => (a.prior j).ok.mul ((a.lane j).ok (h j)).1
  exact ⟨((a.lane 0).ok (h 0)).1,((a.lane 0).ok (h 0)).2,
    partner 1,partner 2,partner 3,rfl,a.draw.isLt⟩

theorem steps_ok (steps : List CameraStep) (h : ∀ a ∈ steps, ∀ j, (a.lane j).valid) :
    List.Forall₂ Flight.valid (steps.map CameraStep.device) (steps.map CameraStep.reference) := by
  induction steps with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (a.ok (h a (by simp))) (ih (fun b hb => h b (by simp [hb])))

/-- SPEC: LightRT spectral_pt/main.c and spt_kernel.h. For a shared event
sequence and supplied scene observations, certify one active lane. -/
theorem prepared_camera (p : Primary) (m : Fuse) (f : Bool) (mode : DeviceMode)
    (x y z band e mis env medium : Input) (cx cy cz : ℕ → ℚ)
    (bits : ℕ) (hl : 380 ≤ magnitudeRat bits) (hu : magnitudeRat bits ≤ 780)
    (steps : List CameraStep) (h : ∀ a ∈ steps, ∀ j, (a.lane j).valid)
    (n : ℕ) (hn : 0 < n) :
    let w := magnitudeRat bits
    let i := cmfIndex w
    let l := miss32 mis.bound ((steps.map CameraStep.device).foldl fly (initialLane true))
      env.bound medium.bound
    let out := output32 p m f mode x.bound y.bound z.bound band.bound
      (cmfValue cx w) (cmfValue cy w) (cmfValue cz w) l e.bound n
    let r := max 0 ((mis.ref:ℝ) * (steps.map CameraStep.reference).foldl flyReal (4/3) *
      env.ref * medium.ref)
    let k := coefficients p
    (i < 80 ∧ 380+5*(i:ℚ) ≤ w ∧ w ≤ 380+5*((i:ℚ)+1)) ∧
    out.1.covers ((k.1*(r*cmfExact cx w*100+x.ref)+k.2.1*(r*cmfExact cy w*100+y.ref)+
      k.2.2*(r*cmfExact cz w*100+z.ref))/n/yIntegral*e.ref) ∧
    out.2.covers (((band.ref:ℝ)+r*100/5)/n) := by
  exact ⟨cmf_index bits hl hu, camera_path p m f mode x.ok y.ok z.ok band.ok
    (cmfValue_ok cx _) (cmfValue_ok cy _) (cmfValue_ok cz _) e.ok
    (initialLane_ok true) (by norm_num) (steps_ok steps h) mis.ok env.ok medium.ok hn⟩

/-- SPEC: LightRT spt_kernel.h spt_roulette. A packet event
supplies optical terms and one common draw. Partner throughputs are
computed from the preceding events. -/
structure PacketEvent where
  lane : Fin 4 → Optical
  draw : Fin 16777216
  roulette : Bool

def PacketEvent.advance (t : Fin 4 → B) (e : PacketEvent) : Fin 4 → B :=
  let a := fun i => (t i).mul (e.lane i).bound
  let q := packetQ (a 0) (a 1) (a 2) (a 3)
  if !e.roulette then a else fun i => rouletteBound (a i) (observed q (gridQ q.v)) (e.draw.val/16777216 : ℚ)

noncomputable def PacketEvent.reference (t : Fin 4 → ℝ) (e : PacketEvent) : Fin 4 → ℝ :=
  let a := fun i => t i * (e.lane i).weight
  let q := packetReal (a 0) (a 1) (a 2) (a 3)
  if !e.roulette then a else fun i => if (e.draw.val:ℝ)/16777216 < q then a i/q else 0

theorem PacketEvent.advance_ok (e : PacketEvent) (valid : ∀ i, (e.lane i).valid)
    {t : Fin 4 → B} {T : Fin 4 → ℝ} (ht : ∀ i, (t i).covers (T i) ∧ 0 ≤ T i)
    (i : Fin 4) :
    (advance t e i).covers (reference T e i) ∧ 0 ≤ reference T e i := by
  let a := fun j => T j * (e.lane j).weight
  have ha := fun j => (ht j).1.mul ((e.lane j).ok (valid j)).1
  have hn : 0 ≤ a i := mul_nonneg (ht i).2 ((e.lane i).ok (valid i)).2
  by_cases roll : e.roulette = true
  case neg =>
    have roll := Bool.eq_false_iff.mpr roll
    simp only [advance, reference, roll, Bool.not_false, ↓reduceIte]
    exact ⟨ha i,hn⟩
  simp only [advance, reference, roll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hm : min (a i) (19/20) ≤ packetReal (a 0) (a 1) (a 2) (a 3) := by
    apply min_le_min _ le_rfl
    fin_cases i <;> simp [le_max_iff]
  constructor
  · have h := rouletteBound_ok (ha i)
      (observed_ok (packetQ_ok (ha 0) (ha 1) (ha 2) (ha 3))
        (gridQ (packetQ ((t 0).mul (e.lane 0).bound) ((t 1).mul (e.lane 1).bound)
          ((t 2).mul (e.lane 2).bound) ((t 3).mul (e.lane 3).bound)).v))
      (show 0 ≤ (e.draw.val:ℚ)/16777216 by positivity) hn hm
    push_cast at h
    exact h
  · split
    next h => exact div_nonneg hn ((show (0:ℝ) ≤ e.draw.val/16777216 by positivity).trans h.le)
    exact le_rfl

theorem packet_chain (steps : List PacketEvent)
    (valid : ∀ e ∈ steps, ∀ i, (e.lane i).valid)
    {t : Fin 4 → B} {T : Fin 4 → ℝ} (ht : ∀ i, (t i).covers (T i) ∧ 0 ≤ T i)
    (i : Fin 4) :
    (steps.foldl PacketEvent.advance t i).covers (steps.foldl PacketEvent.reference T i) ∧
    0 ≤ steps.foldl PacketEvent.reference T i := by
  induction steps generalizing t T with
  | nil => exact ht i
  | cons e es ih =>
    exact ih (fun x hx => valid x (by simp [hx])) (e.advance_ok (valid e (by simp)) ht)

/-- SPEC: LightRT spt_kernel.h spt_start_path. LightBSDF uses three
scaled lanes and a zero fourth lane. The other mode starts all four at one. -/
def packetStart (lb : Bool) (i : Fin 4) : B :=
  if lb && i == 3 then point 0 else initialLane lb

noncomputable def packetStartReal (lb : Bool) (i : Fin 4) : ℝ :=
  if lb && i == 3 then 0 else if lb then 4/3 else 1

theorem packetStart_ok (lb : Bool) (i : Fin 4) :
    (packetStart lb i).covers (packetStartReal lb i) ∧ 0 ≤ packetStartReal lb i := by
  unfold packetStart packetStartReal
  split
  · norm_num [point, B.covers]
  · exact ⟨initialLane_ok lb, by split <;> norm_num⟩

/-- SPEC: LightRT spectral_pt/main.c and spt_kernel.h. For a shared event
sequence and supplied scene observations, certify any lane of a packet. -/
theorem packet_camera (p : Primary) (m : Fuse) (f : Bool) (mode : DeviceMode)
    (x y z band e mis env medium : Input) (cx cy cz : ℕ → ℚ)
    (bits : ℕ) (hl : 380 ≤ magnitudeRat bits) (hu : magnitudeRat bits ≤ 780)
    (lb : Bool) (j : Fin 4) (steps : List PacketEvent) (h : ∀ a ∈ steps, ∀ j, (a.lane j).valid)
    (n : ℕ) (hn : 0 < n) :
    let w := magnitudeRat bits
    let i := cmfIndex w
    let l := miss32 mis.bound (steps.foldl PacketEvent.advance (packetStart lb) j)
      env.bound medium.bound
    let out := output32 p m f mode x.bound y.bound z.bound band.bound
      (cmfValue cx w) (cmfValue cy w) (cmfValue cz w) l e.bound n
    let r := max 0 ((mis.ref:ℝ) * steps.foldl PacketEvent.reference (packetStartReal lb) j *
      env.ref * medium.ref)
    let k := coefficients p
    (i < 80 ∧ 380+5*(i:ℚ) ≤ w ∧ w ≤ 380+5*((i:ℚ)+1)) ∧
    out.1.covers ((k.1*(r*cmfExact cx w*100+x.ref)+k.2.1*(r*cmfExact cy w*100+y.ref)+
      k.2.2*(r*cmfExact cz w*100+z.ref))/n/yIntegral*e.ref) ∧
    out.2.covers (((band.ref:ℝ)+r*100/5)/n) := by
  have hs := packet_chain steps h (t := packetStart lb) (T := packetStartReal lb)
    (packetStart_ok lb) j
  exact ⟨cmf_index bits hl hu, camera_path p m f mode (xs := []) (ys := []) x.ok y.ok z.ok band.ok
    (cmfValue_ok cx _) (cmfValue_ok cy _) (cmfValue_ok cz _) e.ok
    hs.1 hs.2 .nil mis.ok env.ok medium.ok hn⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
