import MtlxSpec.Extension.LightBsdfFilmGather

/-! EXT-SUPPORT: EXT-004 — finite gathering seed coverage. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- SPEC: LightRT spt_kernel.h spt_hash4. Unsigned products and xor shifts. -/
def sptHash4 (a b c d : ℕ) : ℕ :=
  let word := 4294967296
  let h := (a*0x9e3779b1 % word) ^^^ ((b+0x7f4a7c15)*0x85ebca77 % word)
  let h := h ^^^ ((c+0x165667b1)*0xc2b2ae3d % word)
  let h := h ^^^ ((d+0x27d4eb2f)*0x9e3779b1 % word)
  let h := (h ^^^ (h / 65536))*0x7feb352d % word
  let h := (h ^^^ (h / 32768))*0x846ca68b % word
  h ^^^ (h / 65536)

/-- SPEC: LightRT spt_light.h spt_light_iteration. Fixed view pass and pixel. -/
def gatherDraw (seed : ℕ) :=
  sptHash4 0 (0x40000000 ^^^ (seed*65536 % 4294967296)) 0 0 / 256

theorem seed_low (s : ℕ) : gatherDraw s = gatherDraw (s%65536) := by
  have eq : s*65536 % 4294967296 = (s%65536)*65536 % 4294967296 := by omega
  exact congrArg (fun x => sptHash4 0 (0x40000000 ^^^ x) 0 0 / 256) eq

private def safe (k : ℕ) : Bool :=
  decide (267 ≤ k ∧ k < 16777216 ∧
    (k ∈ nearDraws ∨
      ((3*k+805 < 16777216 ∨ 16777216+805 < 3*k) ∧
       (3*k+805 < 33554432 ∨ 33554432+805 < 3*k) ∧ 3*k+805 < 50331648)))

private def tree : ℕ → ℕ → Bool
  | 0, s => safe (gatherDraw s)
  | d+1, s => tree d s && tree d (s+2^d)

private theorem tree_ok (d s i : ℕ) (ht : tree d s = true) (hs : s ≤ i)
    (hi : i < s+2^d) : safe (gatherDraw i) = true := by
  induction d generalizing s with
  | zero => simpa [tree, show i = s by simp at hi; omega] using ht
  | succ d ih =>
    rw [tree, Bool.and_eq_true] at ht
    rw [pow_succ] at hi
    by_cases h : i < s+2^d
    · exact ih _ ht.1 hs h
    exact ih _ ht.2 (by omega) (by omega)

private theorem join (d s : ℕ) (a : tree d s = true)
    (b : tree d (s+2^d) = true) : tree (d+1) s = true := by
  rw [tree, a, b]; rfl

private theorem block0 : tree 11 0 = true := by decide +kernel
private theorem block1 : tree 11 2048 = true := by decide +kernel
private theorem block2 : tree 11 4096 = true := by decide +kernel
private theorem block3 : tree 11 6144 = true := by decide +kernel
private theorem block4 : tree 11 8192 = true := by decide +kernel
private theorem block5 : tree 11 10240 = true := by decide +kernel
private theorem block6 : tree 11 12288 = true := by decide +kernel
private theorem block7 : tree 11 14336 = true := by decide +kernel
private theorem block8 : tree 11 16384 = true := by decide +kernel
private theorem block9 : tree 11 18432 = true := by decide +kernel
private theorem block10 : tree 11 20480 = true := by decide +kernel
private theorem block11 : tree 11 22528 = true := by decide +kernel
private theorem block12 : tree 11 24576 = true := by decide +kernel
private theorem block13 : tree 11 26624 = true := by decide +kernel
private theorem block14 : tree 11 28672 = true := by decide +kernel
private theorem block15 : tree 11 30720 = true := by decide +kernel
private theorem block16 : tree 11 32768 = true := by decide +kernel
private theorem block17 : tree 11 34816 = true := by decide +kernel
private theorem block18 : tree 11 36864 = true := by decide +kernel
private theorem block19 : tree 11 38912 = true := by decide +kernel
private theorem block20 : tree 11 40960 = true := by decide +kernel
private theorem block21 : tree 11 43008 = true := by decide +kernel
private theorem block22 : tree 11 45056 = true := by decide +kernel
private theorem block23 : tree 11 47104 = true := by decide +kernel
private theorem block24 : tree 11 49152 = true := by decide +kernel
private theorem block25 : tree 11 51200 = true := by decide +kernel
private theorem block26 : tree 11 53248 = true := by decide +kernel
private theorem block27 : tree 11 55296 = true := by decide +kernel
private theorem block28 : tree 11 57344 = true := by decide +kernel
private theorem block29 : tree 11 59392 = true := by decide +kernel
private theorem block30 : tree 11 61440 = true := by decide +kernel
private theorem block31 : tree 11 63488 = true := by decide +kernel

private theorem checked : tree 16 0 = true :=
  (join 15 0 (join 14 0 (join 13 0 (join 12 0 (join 11 0 block0 block1) (join 11 4096 block2 block3)) (join 12 8192 (join 11 8192 block4 block5) (join 11 12288 block6 block7))) (join 13 16384 (join 12 16384 (join 11 16384 block8 block9) (join 11 20480 block10 block11)) (join 12 24576 (join 11 24576 block12 block13) (join 11 28672 block14 block15)))) (join 14 32768 (join 13 32768 (join 12 32768 (join 11 32768 block16 block17) (join 11 36864 block18 block19)) (join 12 40960 (join 11 40960 block20 block21) (join 11 45056 block22 block23))) (join 13 49152 (join 12 49152 (join 11 49152 block24 block25) (join 11 53248 block26 block27)) (join 12 57344 (join 11 57344 block28 block29) (join 11 61440 block30 block31)))))

private theorem safe_covered (k i n j : ℕ) (hk : safe k = true)
    (hi : i < n) (hu : n ≤ 64) (hj : j < 3) : gatherCovered i n k j := by
  unfold safe at hk
  obtain ⟨h0, h1, hd⟩ := of_decide_eq_true hk
  unfold gatherCovered
  dsimp only
  intro gap
  have cases : 3*n = 3*i+j*n+1 ∨ 3*n = 3*i+j*n+2 ∨ 3*n = 3*i+j*n+3 := by
    by_cases h : n = 64
    · subst n
      interval_cases j <;> norm_num at gap ⊢ <;> omega
    omega
  have near : k ∈ nearDraws := by
    rcases hd with hd|hd
    · exact hd
    rcases cases with c|c|c <;> omega
  refine ⟨near, ?_⟩
  clear gap hd
  interval_cases j <;> norm_num at cases ⊢ <;> omega

theorem gather_seed_error (seed i n j : ℕ) (hi : i < n) (hn : 16 ≤ n)
    (hu : n ≤ 64) (hj : j < 3) (f : Bool) :
    |shaderThird (gatherHero i n (gatherDraw seed)) j f -
      gatherIdeal i n (gatherDraw seed) j| ≤ 1/5000 := by
  rw [seed_low seed]
  have hs := tree_ok 16 0 (seed%65536) checked (Nat.zero_le _)
    (Nat.mod_lt _ (by decide))
  have hc := safe_covered _ i n j hs hi hu hj
  unfold safe at hs
  exact gather_covered_error i n _ j hi hn hu (of_decide_eq_true hs).2.1 hj f hc

end MtlxSpec.Extension.LightBsdfFilm.F32
