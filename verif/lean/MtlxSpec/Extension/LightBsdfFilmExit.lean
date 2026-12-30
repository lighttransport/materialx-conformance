import MtlxSpec.Extension.LightBsdfFilmScale

/-! EXT-SUPPORT: EXT-004 — lossless exit, tiny terminals and zero-only Airy guard. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- SPEC: LightRT lightbsdf.h lb_stack_power. The q² enclosure includes the
actual radicand returned by the backend, including any contraction. -/
def exitQ (i n c v : ℚ) : B := ⟨v,|v-(n*n-i*i*(1-c*c))|⟩

theorem exitQ_ok (i n c v : ℚ) :
    (exitQ i n c v).covers ((n:ℝ)^2-i^2*(1-c^2)) := by
  unfold exitQ B.covers
  dsimp
  push_cast
  simp only [sq,le_refl]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. A direct root for s and
one real division by the permittivity for p. -/
def losslessExit (q n : B) (r : ℚ) : B × B :=
  let s := rootAt q r
  (s,s.divide (n.mul n))

theorem losslessExit_ok {q n : B} {Q N : ℝ} {r : ℚ}
    (hq : q.covers Q) (hn : n.covers N) (hQ : 0 ≤ Q) (hr : 0 ≤ r)
    (hd : (n.mul n).e < (n.mul n).v) :
    (losslessExit q n r).1.covers (Real.sqrt Q) ∧
    (losslessExit q n r).2.covers (Real.sqrt Q/(N*N)) := by
  have a := rootAt_covers hq hQ hr
  exact ⟨a,a.divide (hn.mul hn) hd⟩

/-- The smallest nonzero reconstruction scale squared vanishes. This
is a kernel boundary test, with no assumption of scene reachability. -/
theorem tiny_exit :
    let q := point (1/2^118)
    let a := losslessExit q (point 2) (root32 q).v
    (q.mul q).v = 0 ∧ (root32 q).v = 1/2^59 ∧
    a.1.e = 0 ∧ a.2.v = 1/2^61 ∧ a.2.e < 1/2^82 := by
  decide +kernel

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Optional common scaling
of four components before computing squared norms. -/
def terminal32 (x y z w : B) : B :=
  stackRatio (sumSquares (x.sub z) (y.sub w)) (sumSquares (x.add z) (y.add w))

theorem terminal32_ok {x y z w : B} {X Y Z W R : ℝ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hf : (X+Z)^2+(Y+W)^2 ≤ 0 → R = 1) :
    (terminal32 x y z w).covers R := by
  simp only [sq] at he hf
  exact stackRatio_covers (((hx.sub hz).mul (hx.sub hz)).add ((hy.sub hw).mul (hy.sub hw)))
    (((hx.add hz).mul (hx.add hz)).add ((hy.add hw).mul (hy.add hw))) hr he hf

theorem scaled_terminal {x y z w : B} {X Y Z W R : ℝ}
    (hx : x.covers X) (hy : y.covers Y) (hz : z.covers Z) (hw : w.covers W)
    (p : ℚ) (hp : 0 < p) (hr : R ∈ Set.Icc (0:ℝ) 1)
    (he : (X-Z)^2+(Y-W)^2 = R*((X+Z)^2+(Y+W)^2))
    (hf : (X+Z)^2+(Y+W)^2 ≤ 0 → R = 1) :
    (terminal32 (x.divide (point p)) (y.divide (point p))
      (z.divide (point p)) (w.divide (point p))).covers R := by
  have h : (point p).e < (point p).v := hp
  have h0 : (0:ℝ) < p := by exact_mod_cast hp
  apply terminal32_ok (hx.divide (point_covers p) h) (hy.divide (point_covers p) h)
    (hz.divide (point_covers p) h) (hw.divide (point_covers p) h) hr
  · simp only [← sub_div,← add_div,div_pow,← add_div,he,mul_div_assoc]
  · simp only [← add_div,div_pow,div_le_iff₀ (show 0 < (p:ℝ)^2 by positivity),zero_mul]
    exact hf

/-- Observe a backend value in place of an enclosed operation. The
residual accounts for flush-to-zero, including input denormals. -/
def observed (a : B) (v : ℚ) : B := ⟨v,a.e+|v-a.v|⟩

theorem observed_ok {a : B} {x : ℝ} (h : a.covers x) (v : ℚ) :
    (observed a v).covers x := by
  unfold observed B.covers
  dsimp
  push_cast
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl h)

theorem flush_budget (v : ℚ) (h : |v| < 1/2^126) :
    (observed (point v) 0).e < 1/2^126 := by simpa [observed,point] using h

/-- SPEC: LightRT lightbsdf.h lb_airy_c. The current fallback is exact
zero. The old positive cutoff is retained in airy32 for comparison. -/
def resonant32 (r u v cs sn : B) : B :=
  let a := (u.mul cs).sub (v.mul sn)
  let b := (u.mul sn).add (v.mul cs)
  stackRatio (sumSquares (r.add a) b)
    (sumSquares ((point 1).add (r.mul a)) (r.mul b))

noncomputable def resonant (r a b : ℝ) : ℝ :=
  let d := (1+r*a)^2+(r*b)^2
  if 0 < d then ((r+a)^2+b^2)/d else 1

theorem resonant_ok {r u v cs sn : B} {R U V C S : ℝ}
    (hr : r.covers R) (hu : u.covers U) (hv : v.covers V)
    (hc : cs.covers C) (hs : sn.covers S) (hr1 : R^2 ≤ 1)
    (hz : U^2+V^2 ≤ 1) (hp : C^2+S^2 = 1) :
    (resonant32 r u v cs sn).covers (resonant R (U*C-V*S) (U*S+V*C)) := by
  have ha := (hu.mul hc).sub (hv.mul hs)
  have hb := (hu.mul hs).add (hv.mul hc)
  have ht := hr.add ha
  have hd := one.add (hr.mul ha)
  have hm := hr.mul hb
  have hn : (U*C-V*S)^2+(U*S+V*C)^2 ≤ 1 := by
    linear_combination hz + (U^2+V^2)*hp
  generalize U*C-V*S = a at *
  generalize U*S+V*C = b at *
  have gap : (R+a)^2+b^2 ≤ (1+R*a)^2+(R*b)^2 := by
    linear_combination mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hn)
  refine stackRatio_covers ((ht.mul ht).add (hb.mul hb)) ((hd.mul hd).add (hm.mul hm)) ?_ ?_ ?_
  · unfold resonant
    dsimp only
    split
    next h => exact ⟨by positivity,(div_le_one h).mpr gap⟩
    exact ⟨zero_le_one,le_rfl⟩
  · unfold resonant
    dsimp only
    split
    next h => simp only [← sq]; exact (div_mul_cancel₀ _ h.ne').symm
    next h => nlinarith [sq_nonneg (R+a),sq_nonneg b]
  · simp only [← sq,resonant]
    intro h
    rw [ite_eq_right (not_lt.mpr h)]

theorem resonance_replay :
    let x := point (1-1/2^21)
    let r := x.neg
    (airy32 r x (point 0) (point 1) (point 0)).v = 1 ∧
    (resonant32 r x (point 0) (point 1) (point 0)).v = 0 := by
  decide +kernel

/-- Upstream index and angle uncertainty enters the phase before wrapping. -/
def internalCos (n c : B) (r : ℚ) : B :=
  rootAt ((((n.sub (point 1)).mul (n.add (point 1))).add (c.mul c)).divide (n.mul n)) r

theorem prepared_phase {n c d nm : B} {N C D L : ℝ} (hn : n.covers N) (hc : c.covers C)
    (hd : d.covers D) (hl : nm.covers L) (hN : 1 ≤ N) (r : ℚ) (hr : 0 ≤ r)
    (hs : (n.mul n).e < (n.mul n).v) (hp : nm.e < nm.v) (q : ℕ)
    (hq : |residual (turns32 n d (internalCos n c r) nm).v q| ≤ 1/2) :
    let x := N*D*Real.sqrt (((N-1)*(N+1)+C*C)/(N*N))/L
    let p := phase32 (turns32 n d (internalCos n c r) nm) q
    p.1.covers (Real.cos (4*Real.pi*x)) ∧ p.2.covers (Real.sin (4*Real.pi*x)) := by
  have h := ((((hn.sub one).mul (hn.add one)).add (hc.mul hc)).divide (hn.mul hn) hs)
  have h0 : 0 ≤ (N-1)*(N+1)+C*C := by nlinarith [sq_nonneg C]
  exact phase32_covers (turns32_covers hn hd (rootAt_covers h (by positivity) hr) hl hp) q hq

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Multiply-add at a
prepared lobe boundary, with or without contraction. -/
def B.mac (a b c : B) (fused : Bool) :=
  if fused then a.fma b c else (a.mul b).add c

theorem B.covers.mac {a b c : B} {x y z : ℝ}
    (ha : a.covers x) (hb : b.covers y) (hc : c.covers z) (fused : Bool) :
    (a.mac b c fused).covers (x*y+z) := by
  cases fused
  · exact (ha.mul hb).add hc
  · exact ha.fma hb hc

/-- SPEC: LightRT lightbsdf.h lb_eval_terms_mode. Prepared directional
weights and lobe values for one reflected channel. The cosine contribution
is outside coat attenuation in reciprocal mode. -/
def finish32 (coat through spec glass cosine : B) (recip fused : Bool) :=
  let main := spec.add glass
  if recip then (through.mac main coat fused).add cosine
  else through.mac (main.add cosine) coat fused

theorem finish32_ok {a b c d e : B} {A B' C D E : ℝ}
    (ha : a.covers A) (hb : b.covers B') (hc : c.covers C)
    (hd : d.covers D) (he : e.covers E) (recip fused : Bool) :
    (finish32 a b c d e recip fused).covers
      (if recip then B'*(C+D)+A+E else B'*(C+D+E)+A) := by
  cases recip
  · exact hb.mac ((hc.add hd).add he) ha fused
  · exact (hb.mac (hc.add hd) ha fused).add he

/-- Full cancellation with a small but nonzero denominator remains transparent. -/
theorem resonance_zero {r : ℝ} (h : r^2 < 1) : resonant r (-r) 0 = 0 := by
  simp [resonant]
  nlinarith


/-- The same corrected value that passes the lossless exit test supplies
the observed root's enclosure for both polarizations. -/
theorem transmitted_exit (mi mn mc : ℕ)
    (hi : 1 ≤ Binary32.magnitudeRat mn ∧ Binary32.magnitudeRat mn < Binary32.magnitudeRat mi ∧
      Binary32.magnitudeRat mi ≤ 3)
    (hc : 0 ≤ Binary32.magnitudeRat mc ∧ Binary32.magnitudeRat mc ≤ 1)
    (mode : Radix.Contraction) (r : ℚ) (hr : 0 ≤ r)
    (hd : let n := point (Binary32.magnitudeRat mn)
          (n.mul n).e < (n.mul n).v) :
    let i := Binary32.magnitudeRat mi
    let n := Binary32.magnitudeRat mn
    let c := Binary32.magnitudeRat mc
    let v := Radix.corrected32 i n c mode
    let q := (n:ℝ)^2-i^2*(1-c^2)
    let a := losslessExit (exitQ i n c v) (point n) r
    0 < v → 0 < q ∧ a.1.covers (Real.sqrt q) ∧ a.2.covers (Real.sqrt q/(n*n)) := by
  intro i n c v q a hv
  have h : 0 < n^2-i^2*(1-c^2) := by
    have hs : 0 < v*(n^2-i^2*(1-c^2)) ∨ (v = 0 ∧ n^2-i^2*(1-c^2) = 0) :=
      Radix.corrected32_sign mi mn mc hi hc mode
    exact pos_of_mul_pos_right (hs.resolve_right (fun H => hv.ne' H.1)) hv.le
  have hq : 0 < q := by unfold q; exact_mod_cast h
  exact ⟨hq,losslessExit_ok (exitQ_ok i n c v) (point_covers n) hq.le hr hd⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
