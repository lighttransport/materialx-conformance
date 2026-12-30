import MtlxSpec.Extension.LightBsdfFilmTransition

/-! EXT-SUPPORT: EXT-004 — radix-512 model of lb_critical_q2. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Radix
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev V (xs : List ℤ) := criticalValue xs 0

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Add aligned coefficients. -/
def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

theorem plus_ok (xs ys : List ℤ) :
    V (plus xs ys) = V xs + V ys ∧
    (plus xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plus,V,criticalValue]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,V,criticalValue]
    | cons y ys =>
      obtain ⟨a,b⟩ := ih ys
      simp only [plus,List.length_cons,b]
      change x+y+512*V (plus xs ys) = x+512*V xs+(y+512*V ys) ∧ _
      omega

theorem scale_ok (x : ℤ) (ys : List ℤ) :
    V (ys.map (x * ·)) = x * V ys := by
  induction ys with
  | nil => simp [V,criticalValue]
  | cons y ys ih =>
    change x*y+512*V (ys.map (x * ·)) = x*(y+512*V ys)
    rw [ih]
    ring

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. One shifted row per outer iteration. -/
def conv : List ℤ → List ℤ → List ℤ
  | [], ys => List.replicate ys.length 0
  | x :: xs, ys => plus (ys.map (x * ·)) (0 :: conv xs ys)

theorem zeros (n : ℕ) (xs : List ℤ) :
    V (List.replicate n 0 ++ xs) = 512^n * V xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change 0 + 512 * V _ = _
    rw [ih,pow_succ]
    ring

theorem conv_ok (xs ys : List ℤ) :
    V (conv xs ys) = V xs * V ys ∧
    (conv xs ys).length = xs.length + ys.length := by
  induction xs with
  | nil =>
    have h := zeros ys.length []
    simp [V,criticalValue] at h
    simp [conv,V,criticalValue,h]
  | cons x xs ih =>
    rw [conv,(plus_ok _ _).1,(plus_ok _ _).2,scale_ok]
    simp only [List.length_cons,List.length_map,ih.2]
    change x*V ys+(0+512*V (conv xs ys)) = (x+512*V xs)*V ys ∧ _
    rw [ih.1]
    exact ⟨by ring,by omega⟩

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Normalize all except the high digit. -/
def norm (bias : ℤ) : List ℤ → ℤ → List ℤ
  | [], _ => []
  | [d], c => [d+c]
  | d :: e :: ds, c => ((d+c+512*bias)%512) ::
      norm bias (e :: ds) ((d+c+512*bias)/512-bias)

theorem norm_ok (bias : ℤ) (ds : List ℤ) (c : ℤ) (h : ds ≠ []) :
    V (norm bias ds c) = V ds + c ∧ (norm bias ds c).length = ds.length := by
  induction ds generalizing c with
  | nil => contradiction
  | cons d ds ih =>
    cases ds with
    | nil => simp [norm,V,criticalValue]
    | cons e es =>
      obtain ⟨a,b⟩ := ih ((d+c+512*bias)/512-bias) (by simp)
      rw [norm,List.length_cons,b]
      change _%512+512*V (norm bias (e::es) _) = d+512*V (e::es)+c ∧ _
      rw [a]
      exact ⟨by omega,rfl⟩

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Emit low digits with a signed carry. -/
def emit (s : ℤ) : List ℤ → ℤ → List ℤ
  | [], _ => []
  | d :: ds, c => ((512+s*d+c)%512) :: emit s ds ((512+s*d+c)/512-1)

theorem emit_ok (s : ℤ) (ds : List ℤ) (c : ℤ)
    (h : 0 ≤ s*V ds+c ∧ s*V ds+c < 512^ds.length) :
    V (emit s ds c) = s*V ds+c ∧ (emit s ds c).length = ds.length := by
  induction ds generalizing c with
  | nil =>
    simp [V,criticalValue] at h
    simp [emit,V,criticalValue,show c = 0 by omega]
  | cons d ds ih =>
    rw [List.length_cons,pow_succ] at h
    change 0 ≤ s*(d+512*V ds)+c ∧ s*(d+512*V ds)+c < _ at h
    rw [mul_add, show s*(512*V ds) = 512*(s*V ds) by ring] at h
    obtain ⟨a,b⟩ := ih ((512+s*d+c)/512-1) (by omega)
    rw [emit,List.length_cons,b]
    change _%512+512*V (emit s ds _) = s*(d+512*V ds)+c ∧ _
    rw [a,mul_add s,show s*(512*V ds) = 512*(s*V ds) by ring]
    exact ⟨by omega,rfl⟩

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Split an encoded input. -/
def digits (m : ℕ) (x : ℤ) := emit 1 (List.replicate m 0) x

theorem digits_ok (m : ℕ) (x : ℤ) (h : 0 ≤ x ∧ x < 512^m) :
    V (digits m x) = x ∧ (digits m x).length = m := by
  have z : V (List.replicate m 0) = 0 := by
    simpa [V,criticalValue] using zeros m []
  simpa [digits,z] using emit_ok 1 (List.replicate m 0) x (by simpa [z] using h)

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Form p, square, subtract and normalize. -/
def signed (i n c : ℤ) :=
  let p := norm 0 (conv (digits 3 i) (digits 4 c)) 0
  let t := conv (digits 3 (i-n)) (digits 3 (i+n))
  norm 8192 (plus (conv p p) (List.replicate 8 0 ++ t.map ((-1:ℤ) * ·))) 0

theorem signed_ok (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) :
    V (signed i n c) = criticalCode i n c ∧ (signed i n c).length = 14 := by
  have a := digits_ok 3 i (by omega)
  have b := digits_ok 4 c (by omega)
  have d := digits_ok 3 (i-n) (by omega)
  have e := digits_ok 3 (i+n) (by omega)
  have p := norm_ok 0 (conv (digits 3 i) (digits 4 c)) 0
    (by apply List.ne_nil_of_length_pos; rw [(conv_ok _ _).2,a.2,b.2]; decide)
  simp only [(conv_ok _ _).1,(conv_ok _ _).2,a.1,a.2,b.1,b.2,add_zero] at p
  unfold signed
  dsimp only
  rw [(norm_ok _ _ _ ?_).1,(norm_ok _ _ _ ?_).2]
  ·
    simp only [(plus_ok _ _).1,(plus_ok _ _).2,(conv_ok _ _).1,(conv_ok _ _).2,
      zeros,scale_ok,List.length_append,List.length_replicate,List.length_map,
      d.1,d.2,e.1,e.2,p.1,p.2,criticalCode]
    exact ⟨by ring,by decide⟩
  all_goals
    apply List.ne_nil_of_length_pos
    simp only [(plus_ok _ _).2,(conv_ok _ _).2,List.length_append,
      List.length_replicate,List.length_map,d.2,e.2,p.2]
    decide

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Read the signed high digit. -/
def high : List ℤ → ℤ
  | [] => 0
  | [d] => d
  | _ :: e :: es => high (e :: es)

theorem high_neg (ds : List ℤ) (c : ℤ) (h : ds ≠ []) :
    high (norm 8192 ds c) < 0 ↔ V ds + c < 0 := by
  induction ds generalizing c with
  | nil => contradiction
  | cons d ds ih =>
    cases ds with
    | nil => simp [norm,high,V,criticalValue]
    | cons e es =>
      have step (x : ℤ) (ys : List ℤ) (hy : ys ≠ []) : high (x::ys) = high ys := by
        cases ys with
        | nil => contradiction
        | cons => rfl
      rw [norm,step,ih]
      · change _ ↔ d+512*V (e::es)+c < 0
        omega
      · simp
      · apply List.ne_nil_of_length_pos
        rw [(norm_ok _ _ _ (by simp)).2]
        simp

theorem signed_neg (i n c : ℤ) :
    high (signed i n c) < 0 ↔ V (signed i n c) < 0 := by
  unfold signed
  dsimp only
  generalize plus _ _ = ds
  by_cases h : ds = []
  · simp [h,norm,V,criticalValue,high]
  rw [high_neg _ _ h,(norm_ok _ _ _ h).1]

theorem fits (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) : |criticalCode i n c| < 512^14 := by
  have hp : 0 ≤ i*c := mul_nonneg (by omega) hc.1
  have hu : i*c ≤ 3*2^23*2^36 := mul_le_mul hi.2.2 hc.2.le hc.1 (by norm_num)
  have hs := pow_le_pow_left₀ hp hu 2
  have ht : (i-n)*(i+n) ≤ (3*2^23)*(6*2^23) :=
    mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have hl : 0 ≤ (i-n)*(i+n) := mul_nonneg (by omega) (by omega)
  unfold criticalCode
  rw [abs_lt]
  have := sq_nonneg (i*c)
  omega

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Recover the unsigned digits. -/
def magnitude (ds : List ℤ) := emit (if high ds < 0 then -1 else 1) ds 0

theorem magnitude_ok (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) :
    V (magnitude (signed i n c)) = |criticalCode i n c| ∧
    (magnitude (signed i n c)).length = 14 := by
  obtain ⟨a,b⟩ := signed_ok i n c hi hc
  have he : (if high (signed i n c) < 0 then -1 else 1) * V (signed i n c) + 0 =
      |criticalCode i n c| := by
    simp only [signed_neg,a]
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (le_of_not_gt h)]
  unfold magnitude
  simpa only [he,b] using emit_ok (if high (signed i n c) < 0 then -1 else 1)
    (signed i n c) 0 (by rw [he,b]; exact ⟨abs_nonneg _,fits i n c hi hc⟩)

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Round the addition before
the exact power-of-two division, starting at the least significant digit. -/
def restore (r : ℚ → ℚ) : List ℤ → ℚ → ℚ
  | [], v => v
  | d :: ds, v => restore r ds (r (v+d)/512)

theorem restore_exact (ds : List ℤ) (v : ℚ) :
    restore id ds v = (v + V ds)/512^ds.length := by
  induction ds generalizing v with
  | nil => simp [restore,V,criticalValue]
  | cons d ds ih =>
    rw [restore,ih,List.length_cons,pow_succ]
    change ((v+d)/512+(V ds:ℚ))/_ = (v+((d+512*V ds:ℤ):ℚ))/_
    push_cast
    ring

theorem recovered (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) :
    let ds := signed i n c
    (if high ds < 0 then (-1:ℚ) else 1) * restore id (magnitude ds) 0 * 256 =
      (criticalCode i n c:ℚ)/2^118 := by
  obtain ⟨a,b⟩ := magnitude_ok i n c hi hc
  dsimp only
  simp only [restore_exact,a,b,signed_neg,(signed_ok i n c hi hc).1]
  split
  · rename_i h
    rw [abs_of_neg h,Int.cast_neg]
    ring
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]
    ring

theorem emit_range (s : ℤ) (ds : List ℤ) (c : ℤ) :
    ∀ x ∈ emit s ds c, 0 ≤ x ∧ x ≤ 511 := by
  induction ds generalizing c with
  | nil => simp [emit]
  | cons d ds ih =>
    rw [emit,List.forall_mem_cons]
    exact ⟨by omega,ih _⟩

theorem V_nonneg (ds : List ℤ) (h : ∀ x ∈ ds, 0 ≤ x ∧ x ≤ 511) : 0 ≤ V ds := by
  induction ds with
  | nil => simp [V,criticalValue]
  | cons d ds ih =>
    rw [List.forall_mem_cons] at h
    change 0 ≤ d + 512*V ds
    have := ih h.2
    omega

theorem restore_bounds (r : ℚ → ℚ) (l u : ℚ) (hl : 0 ≤ l ∧ l ≤ 1) (hu : 1 ≤ u)
    (hr : ∀ x, (x = 0 ∨ 1/2^118 ≤ x) → x ≤ 512 → l*x ≤ r x ∧ r x ≤ u*x ∧ r x ≤ 512)
    (ds : List ℤ) (hd : ∀ x ∈ ds, 0 ≤ x ∧ x ≤ 511)
    (v : ℚ) (hv : 0 ≤ v ∧ v ≤ 1) (hlow : 512/513 ≤ l)
    (j : ℕ) (hj : ds.length + j ≤ 14) (hmin : v = 0 ∨ 1/513^j ≤ v) :
    l^ds.length * restore id ds v ≤ restore r ds v ∧
    restore r ds v ≤ u^ds.length * restore id ds v := by
  induction ds generalizing v j with
  | nil => simp [restore]
  | cons d ds ih =>
    rw [List.forall_mem_cons] at hd
    have h0 : (0:ℚ) ≤ d := by exact_mod_cast hd.1.1
    have h1 : (d:ℚ) ≤ 511 := by exact_mod_cast hd.1.2
    have hj' : j ≤ 13 := by simp only [List.length_cons] at hj; omega
    have hm : v+d = 0 ∨ 1/513^j ≤ v+d := by
      rcases hmin with rfl | h
      · by_cases hz : d = 0
        · simp [hz]
        have hp : (1:ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        right
        rw [zero_add,div_le_iff₀ (by positivity)]
        exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
      · exact Or.inr (by linarith)
    have hrange : v+d = 0 ∨ 1/2^118 ≤ v+d := by
      refine hm.imp_right (fun h => le_trans ?_ h)
      apply one_div_le_one_div_of_le (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 513) hj').trans (by norm_num)
    obtain ⟨a,b,g⟩ := hr (v+d) hrange (by linarith [hv.2])
    have hnext : r (v+d)/512 = 0 ∨ 1/513^(j+1) ≤ r (v+d)/512 := by
      rcases hm with hz | hm
      · rw [hz] at a b ⊢
        left
        linarith
      · right
        rw [pow_succ,← div_div]
        have hh := mul_le_mul hlow hm (by positivity) hl.1
        linarith
    have hn : (0:ℚ) ≤ V ds := by exact_mod_cast V_nonneg ds hd.2
    have h2 := ih hd.2 (r (v+d)/512)
      ⟨by linarith [mul_nonneg hl.1 (add_nonneg hv.1 h0)],by linarith⟩ (j+1) (by simp only [List.length_cons] at hj; omega) hnext
    rw [restore,restore,List.length_cons,pow_succ,pow_succ,mul_assoc,mul_assoc]
    refine ⟨le_trans ?_ h2.1,le_trans h2.2 ?_⟩
    · apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl.1 _)
      rw [restore_exact,restore_exact,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp
      linarith [mul_le_mul_of_nonneg_right hl.2 hn]
    · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ u) _)
      rw [restore_exact,restore_exact,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp
      linarith [mul_le_mul_of_nonneg_right hu hn]

/-- With normal binary32 relative error per addition and exact binary shifts,
the final relative error is below 8.35e-7, including exact recovery at zero. -/
theorem recovered_error (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) (r : ℚ → ℚ)
    (hr : ∀ x, (x = 0 ∨ 1/2^118 ≤ x) → x ≤ 512 →
      (1-1/2^24)*x ≤ r x ∧ r x ≤ (1+1/2^24)*x ∧ r x ≤ 512) :
    let ds := signed i n c
    let exactQ := (criticalCode i n c:ℚ)/2^118
    |(if high ds < 0 then (-1:ℚ) else 1) * restore r (magnitude ds) 0 * 256 - exactQ|
      ≤ 835/10^9 * |exactQ| := by
  let ds := signed i n c
  have len : (magnitude ds).length = 14 := (magnitude_ok i n c hi hc).2
  have h := restore_bounds r (1-1/2^24) (1+1/2^24) (by norm_num) (by norm_num) hr
    (magnitude ds) (emit_range _ _ _) 0 (by norm_num) (by norm_num) 0 (by omega) (Or.inl rfl)
  rw [len] at h
  have hn : 0 ≤ restore id (magnitude ds) 0 := by
    rw [restore_exact]
    have : 0 ≤ V (magnitude ds) := V_nonneg _ (emit_range _ _ _)
    positivity
  have hl : (1:ℚ)-835/10^9 ≤ (1-1/2^24)^14 := by norm_num
  have hu : (1+1/2^24:ℚ)^14 ≤ 1+835/10^9 := by norm_num
  have a := (mul_le_mul_of_nonneg_right hl hn).trans h.1
  have b := h.2.trans (mul_le_mul_of_nonneg_right hu hn)
  dsimp only
  rw [← recovered i n c hi hc]
  change |(if high ds < 0 then (-1:ℚ) else 1) * restore r (magnitude ds) 0 * 256 -
    (if high ds < 0 then (-1:ℚ) else 1) * restore id (magnitude ds) 0 * 256| ≤
    835/10^9 * |(if high ds < 0 then (-1:ℚ) else 1) * restore id (magnitude ds) 0 * 256|
  split
  · rw [abs_of_nonpos (by linarith : (-1:ℚ)*restore id (magnitude ds) 0*256 ≤ 0),
        abs_le]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ 1*restore id (magnitude ds) 0*256),
        abs_le]
    constructor <;> linarith

end MtlxSpec.Extension.LightBsdfFilm.F32.Radix
