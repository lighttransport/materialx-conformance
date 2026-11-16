import MtlxSpec.IdealCapCell
import MtlxSpec.IdealNormalizeUpper
import MtlxSpec.IdealSquareExpr
import MtlxSpec.HalfCellResponse

/-! Ideal anisotropic raw and normalized half-vector cell enclosures.
SPEC: MaterialX.PBRSpec.md L319-350
The real-only producer rejects unresolved clamp or nonpositive length boxes.
No finite sampler error or rejected-cell integral bound is assumed here.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def intersectIdealEnclosures (a b : Enclosure) : Enclosure :=
  ⟨upperBits a.lower b.lower,lowerBits a.upper b.upper⟩

theorem intersectIdealEnclosures_sound (a b : Enclosure) (x : ℝ)
    (ha : a.Contains x) (hb : b.Contains x) : (intersectIdealEnclosures a b).Contains x := by
  have hlf : exponent (upperBits a.lower b.lower)<255 := by
    unfold upperBits
    split_ifs <;> first | exact ha.1.1 | exact hb.1.1
  have huf : exponent (lowerBits a.upper b.upper)<255 := by
    unfold lowerBits
    split_ifs <;> first | exact ha.1.2 | exact hb.1.2
  have hl : (value (upperBits a.lower b.lower):ℝ)≤x := by
    unfold upperBits
    split_ifs <;> first | exact ha.2.1 | exact hb.2.1
  have hu : x≤(value (lowerBits a.upper b.upper):ℝ) := by
    unfold lowerBits
    split_ifs <;> first | exact ha.2.2 | exact hb.2.2
  exact ⟨⟨hlf,huf⟩,hl,hu⟩

abbrev IdealHalfInputBox := Fin 8 → Enclosure

def idealHalfBoxEnv (box : IdealHalfInputBox) (i : Nat) : Enclosure := box ⟨i%8,Nat.mod_lt _ (by norm_num)⟩
noncomputable def idealHalfRealEnv (ax ay : ℝ) (stretched cap : Vec) (i : Nat) : ℝ :=
  (![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) ⟨i%8,Nat.mod_lt _ (by norm_num)⟩

def idealRawComponentExpr (k : Nat) : Expr :=
  if k=0 then .mul (.var 0) (.add (.var 2) (.var 5))
  else if k=1 then .mul (.var 1) (.add (.var 3) (.var 6))
  else .ifLE0 (.add (.var 4) (.var 7)) exprZero (.add (.var 4) (.var 7))
def idealRawLengthExpr : Expr := .sqrt
  (.add (.add (.mul (idealRawComponentExpr 0) (idealRawComponentExpr 0))
    (.mul (idealRawComponentExpr 1) (idealRawComponentExpr 1)))
    (.mul (idealRawComponentExpr 2) (idealRawComponentExpr 2)))
def idealHalfComponentExpr (k : Nat) : Expr := .divide (idealRawComponentExpr k) idealRawLengthExpr

noncomputable def idealRawVector (ax ay : ℝ) (stretched cap : Vec) : Vec :=
  ![ax*(stretched 0+cap 0),ay*(stretched 1+cap 1),max (stretched 2+cap 2) 0]

theorem idealRawComponentExpr_real (ax ay : ℝ) (stretched cap : Vec) (k : Fin 3) :
    (idealRawComponentExpr k).real (idealHalfRealEnv ax ay stretched cap)=idealRawVector ax ay stretched cap k := by
  fin_cases k <;> simp [idealRawComponentExpr,Expr.real,idealHalfRealEnv,idealRawVector,exprZero_real]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem idealHalfComponentExpr_real (ax ay : ℝ) (stretched cap : Vec) (k : Fin 3) :
    (idealHalfComponentExpr k).real (idealHalfRealEnv ax ay stretched cap)=
      normalizedReal (idealRawVector ax ay stretched cap) k := by
  simp only [idealHalfComponentExpr,Expr.real,idealRawLengthExpr]
  rw [idealRawComponentExpr_real ax ay stretched cap k]
  have h0 := idealRawComponentExpr_real ax ay stretched cap (0:Fin 3)
  have h1 := idealRawComponentExpr_real ax ay stretched cap (1:Fin 3)
  have h2 := idealRawComponentExpr_real ax ay stretched cap (2:Fin 3)
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h0 h1 h2
  rw [h0,h1,h2]
  rfl

def idealRawNormalizedUpperComponent (box : IdealHalfInputBox) (k : Fin 3) : Option Enclosure := do
  let x ← (idealRawComponentExpr 0).idealRange (idealHalfBoxEnv box)
  let y ← (idealRawComponentExpr 1).idealRange (idealHalfBoxEnv box)
  let z ← (idealRawComponentExpr 2).idealRange (idealHalfBoxEnv box)
  match k.val with
  | 0 => signedNormalizedUpper y z x
  | 1 => signedNormalizedUpper x z y
  | _ => signedNormalizedUpper x y z

theorem idealRawNormalizedUpperComponent_sound (box : IdealHalfInputBox) (k : Fin 3) (out : Enclosure)
    (h : idealRawNormalizedUpperComponent box k=some out) (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i)) :
    out.Finite ∧ normalizedReal (idealRawVector ax ay stretched cap) k≤(value out.upper:ℝ) := by
  unfold idealRawNormalizedUpperComponent at h
  obtain ⟨xb,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yb,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zb,hz,h⟩ := bindSome_exists _ _ _ h
  have he : ∀ i, (idealHalfBoxEnv box i).Contains (idealHalfRealEnv ax ay stretched cap i) := fun i => hi _
  have hx := Expr.idealRange_sound _ _ _ he _ hx
  have hy := Expr.idealRange_sound _ _ _ he _ hy
  have hz := Expr.idealRange_sound _ _ _ he _ hz
  have h0 := idealRawComponentExpr_real ax ay stretched cap (⟨0,by decide⟩:Fin 3)
  have h1 := idealRawComponentExpr_real ax ay stretched cap (⟨1,by decide⟩:Fin 3)
  have h2 := idealRawComponentExpr_real ax ay stretched cap (⟨2,by decide⟩:Fin 3)
  change (idealRawComponentExpr 0).real _ = _ at h0
  change (idealRawComponentExpr 1).real _ = _ at h1
  change (idealRawComponentExpr 2).real _ = _ at h2
  rw [h0] at hx
  rw [h1] at hy
  rw [h2] at hz
  fin_cases k
  · have hb := signedNormalizedUpper_sound yb zb xb out h _ _ _ hy hz hx
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb
  · have hb := signedNormalizedUpper_sound xb zb yb out h _ _ _ hx hz hy
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb
  · have hb := signedNormalizedUpper_sound xb yb zb out h _ _ _ hx hy hz
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb

def idealRawNormalizedUpper (box : IdealHalfInputBox) : Option Enclosure :=
  idealRawNormalizedUpperComponent box 2

theorem idealRawNormalizedUpper_sound (box : IdealHalfInputBox) (out : Enclosure)
    (h : idealRawNormalizedUpper box=some out) (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i)) :
    out.Finite ∧ normalizedReal (idealRawVector ax ay stretched cap) 2≤(value out.upper:ℝ) :=
  idealRawNormalizedUpperComponent_sound box 2 out h ax ay stretched cap hi

def idealRawNormalizedLowerComponent (box : IdealHalfInputBox) (k : Fin 3) : Option Enclosure := do
  let x ← (idealRawComponentExpr 0).idealRange (idealHalfBoxEnv box)
  let y ← (idealRawComponentExpr 1).idealRange (idealHalfBoxEnv box)
  let z ← (idealRawComponentExpr 2).idealRange (idealHalfBoxEnv box)
  match k.val with
  | 0 => signedNormalizedLower y z x
  | 1 => signedNormalizedLower x z y
  | _ => signedNormalizedLower x y z

theorem idealRawNormalizedLowerComponent_sound (box : IdealHalfInputBox) (k : Fin 3) (out : Enclosure)
    (h : idealRawNormalizedLowerComponent box k=some out) (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i)) :
    out.Finite ∧ (value out.lower:ℝ)≤normalizedReal (idealRawVector ax ay stretched cap) k := by
  unfold idealRawNormalizedLowerComponent at h
  obtain ⟨xb,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yb,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zb,hz,h⟩ := bindSome_exists _ _ _ h
  have he : ∀ i, (idealHalfBoxEnv box i).Contains (idealHalfRealEnv ax ay stretched cap i) := fun i => hi _
  have hx := Expr.idealRange_sound _ _ _ he _ hx
  have hy := Expr.idealRange_sound _ _ _ he _ hy
  have hz := Expr.idealRange_sound _ _ _ he _ hz
  have h0 := idealRawComponentExpr_real ax ay stretched cap (⟨0,by decide⟩:Fin 3)
  have h1 := idealRawComponentExpr_real ax ay stretched cap (⟨1,by decide⟩:Fin 3)
  have h2 := idealRawComponentExpr_real ax ay stretched cap (⟨2,by decide⟩:Fin 3)
  change (idealRawComponentExpr 0).real _ = _ at h0
  change (idealRawComponentExpr 1).real _ = _ at h1
  change (idealRawComponentExpr 2).real _ = _ at h2
  rw [h0] at hx
  rw [h1] at hy
  rw [h2] at hz
  fin_cases k
  · have hb := signedNormalizedLower_sound yb zb xb out h _ _ _ hy hz hx
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb
  · have hb := signedNormalizedLower_sound xb zb yb out h _ _ _ hx hz hy
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb
  · have hb := signedNormalizedLower_sound xb yb zb out h _ _ _ hx hy hz
    simpa [normalizedReal,dot,idealRawVector,pow_two,add_comm,add_left_comm,add_assoc] using hb

def idealRawNormalizedLower (box : IdealHalfInputBox) : Option Enclosure :=
  idealRawNormalizedLowerComponent box 2

theorem idealRawNormalizedLower_sound (box : IdealHalfInputBox) (out : Enclosure)
    (h : idealRawNormalizedLower box=some out) (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i)) :
    out.Finite ∧ (value out.lower:ℝ)≤normalizedReal (idealRawVector ax ay stretched cap) 2 :=
  idealRawNormalizedLowerComponent_sound box 2 out h ax ay stretched cap hi

def tightenIdealHalfComponentUpper (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure) : Enclosure :=
  match idealRawNormalizedUpperComponent box k with
  | none => original
  | some out => if value out.upper<value original.upper then ⟨original.lower,out.upper⟩ else original

theorem tightenIdealHalfComponentUpper_sound (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure)
    (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i))
    (ho : original.Contains (normalizedReal (idealRawVector ax ay stretched cap) k)) :
    (tightenIdealHalfComponentUpper box k original).Contains (normalizedReal (idealRawVector ax ay stretched cap) k) := by
  unfold tightenIdealHalfComponentUpper
  cases h : idealRawNormalizedUpperComponent box k with
  | none => exact ho
  | some out =>
    have hb := idealRawNormalizedUpperComponent_sound box k out h ax ay stretched cap hi
    dsimp only
    split_ifs
    · exact ⟨⟨ho.1.1,hb.1.2⟩,ho.2.1,hb.2⟩
    · exact ho

def tightenIdealHalfComponentLower (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure) : Enclosure :=
  match idealRawNormalizedLowerComponent box k with
  | none => original
  | some out => if value original.lower<value out.lower then ⟨out.lower,original.upper⟩ else original

theorem tightenIdealHalfComponentLower_sound (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure)
    (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i))
    (ho : original.Contains (normalizedReal (idealRawVector ax ay stretched cap) k)) :
    (tightenIdealHalfComponentLower box k original).Contains (normalizedReal (idealRawVector ax ay stretched cap) k) := by
  unfold tightenIdealHalfComponentLower
  cases h : idealRawNormalizedLowerComponent box k with
  | none => exact ho
  | some out =>
    have hb := idealRawNormalizedLowerComponent_sound box k out h ax ay stretched cap hi
    dsimp only
    split_ifs
    · exact ⟨⟨hb.1.1,ho.1.2⟩,hb.2,ho.2.2⟩
    · exact ho

def tightenIdealHalfComponent (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure) : Enclosure :=
  tightenIdealHalfComponentLower box k (tightenIdealHalfComponentUpper box k original)

theorem tightenIdealHalfComponent_sound (box : IdealHalfInputBox) (k : Fin 3) (original : Enclosure)
    (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i))
    (ho : original.Contains (normalizedReal (idealRawVector ax ay stretched cap) k)) :
    (tightenIdealHalfComponent box k original).Contains (normalizedReal (idealRawVector ax ay stretched cap) k) :=
  tightenIdealHalfComponentLower_sound box k _ ax ay stretched cap hi
    (tightenIdealHalfComponentUpper_sound box k original ax ay stretched cap hi ho)

def tightenIdealHalfZ (box : IdealHalfInputBox) (original : Enclosure) : Enclosure :=
  tightenIdealHalfComponent box 2 original

theorem tightenIdealHalfZ_sound (box : IdealHalfInputBox) (original : Enclosure)
    (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i))
    (ho : original.Contains (normalizedReal (idealRawVector ax ay stretched cap) 2)) :
    (tightenIdealHalfZ box original).Contains (normalizedReal (idealRawVector ax ay stretched cap) 2) :=
  tightenIdealHalfComponent_sound box 2 original ax ay stretched cap hi ho

structure IdealHalfCellCertificate where
  length : Enclosure
  x : Enclosure
  y : Enclosure
  z : Enclosure

def certifyIdealHalfCell (box : IdealHalfInputBox) : Option IdealHalfCellCertificate := do
  let length ← idealRawLengthExpr.idealRange (idealHalfBoxEnv box)
  if 0<value length.lower then do
    let x ← (idealHalfComponentExpr 0).idealRange (idealHalfBoxEnv box)
    let y ← (idealHalfComponentExpr 1).idealRange (idealHalfBoxEnv box)
    let z ← (idealHalfComponentExpr 2).idealRange (idealHalfBoxEnv box)
    some ⟨length,tightenIdealHalfComponent box 0 x,tightenIdealHalfComponent box 1 y,tightenIdealHalfZ box z⟩
  else none

def idealHalfCellBox (out : IdealHalfCellCertificate) : Fin 3 → Enclosure := ![out.x,out.y,out.z]

theorem certifyIdealHalfCell_sound (box : IdealHalfInputBox) (out : IdealHalfCellCertificate)
    (h : certifyIdealHalfCell box=some out) (ax ay : ℝ) (stretched cap : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,stretched 0,stretched 1,stretched 2,cap 0,cap 1,cap 2] : Fin 8 → ℝ) i)) :
    ∀ k, (idealHalfCellBox out k).Contains (normalizedReal (idealRawVector ax ay stretched cap) k) := by
  unfold certifyIdealHalfCell at h
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hpos
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have henv : ∀ i, (idealHalfBoxEnv box i).Contains (idealHalfRealEnv ax ay stretched cap i) := fun i => hi _
  intro k
  fin_cases k
  · change (tightenIdealHalfComponent box 0 x).Contains _
    apply tightenIdealHalfComponent_sound box 0 x ax ay stretched cap hi
    have hk := idealHalfComponentExpr_real ax ay stretched cap (0:Fin 3)
    simp only [Fin.val_zero] at hk
    simpa only [hk] using (Expr.idealRange_sound _ _ _ henv _ hx)
  · change (tightenIdealHalfComponent box 1 y).Contains _
    apply tightenIdealHalfComponent_sound box 1 y ax ay stretched cap hi
    have hk := idealHalfComponentExpr_real ax ay stretched cap (1:Fin 3)
    simp only [Fin.val_one] at hk
    simpa only [hk] using (Expr.idealRange_sound _ _ _ henv _ hy)
  · change (tightenIdealHalfZ box z).Contains _
    apply tightenIdealHalfZ_sound box z ax ay stretched cap hi
    have hk := idealHalfComponentExpr_real ax ay stretched cap (2:Fin 3)
    simp only [Fin.val_two] at hk
    rw [← hk]
    exact Expr.idealRange_sound _ _ _ henv _ hz


def idealVndfHalfInputBox (ax ay : Bits) (s : StretchedViewCertificate) (c : IdealCapCellCertificate) : IdealHalfInputBox :=
  ![⟨ax,ax⟩,⟨ay,ay⟩,s.x,s.y,s.z,c.x,c.y,c.height]

def correlatedRawNormExpr (m : Bits) : Expr :=
  let pair := fun k => Expr.add (.var (2+k)) (.var (5+k))
  let sc := Expr.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7))
  .add (.add (.add (.mul (.lit m) (.mul exprTwo (.add exprOne sc)))
    (.mul (.sub (exprSquare (.var 0)) (.lit m)) (exprSquare (pair 0))))
    (.mul (.sub (exprSquare (.var 1)) (.lit m)) (exprSquare (pair 1))))
    (.mul (.sub exprOne (.lit m)) (exprSquare (pair 2)))

theorem correlatedRawNormExpr_real (m : Bits) (ax ay : ℝ) (s c : Vec)
    (hs : dot s s=1) (hc : dot c c=1) (hz : 0≤s 2+c 2) :
    (correlatedRawNormExpr m).real (idealHalfRealEnv ax ay s c)=
      dot (idealRawVector ax ay s c) (idealRawVector ax ay s c) := by
  have hn := capRaw_norm s c hs hc
  simp only [dot,capRaw] at hn
  simp [correlatedRawNormExpr,exprSquare,Expr.real,exprOne_real,exprTwo_real,
    idealHalfRealEnv,idealRawVector,dot,max_eq_left hz]
  linear_combination -(value m:ℝ)*hn

theorem idealRawLengthExpr_real (ax ay : ℝ) (s c : Vec) :
    idealRawLengthExpr.real (idealHalfRealEnv ax ay s c)=
      Real.sqrt (dot (idealRawVector ax ay s c) (idealRawVector ax ay s c)) := by
  simp only [idealRawLengthExpr,Expr.real]
  have h0 := idealRawComponentExpr_real ax ay s c (0:Fin 3)
  have h1 := idealRawComponentExpr_real ax ay s c (1:Fin 3)
  have h2 := idealRawComponentExpr_real ax ay s c (2:Fin 3)
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at h0 h1 h2
  rw [h0,h1,h2]
  rfl

theorem certifyIdealHalfCell_length (box : IdealHalfInputBox) (out : IdealHalfCellCertificate)
    (h : certifyIdealHalfCell box=some out) (ax ay : ℝ) (s c : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,s 0,s 1,s 2,c 0,c 1,c 2] : Fin 8 → ℝ) i)) :
    out.length.Contains (Real.sqrt (dot (idealRawVector ax ay s c) (idealRawVector ax ay s c))) := by
  unfold certifyIdealHalfCell at h
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have he : ∀ i, (idealHalfBoxEnv box i).Contains (idealHalfRealEnv ax ay s c i) := fun i => hi _
  simpa only [idealRawLengthExpr_real] using (Expr.idealRange_sound _ _ _ he _ hl)

def correlatedHalfCandidate (box : IdealHalfInputBox) (m : Bits) (original : IdealHalfCellCertificate) : Option IdealHalfCellCertificate := do
  let bound ← (Expr.sqrt (correlatedRawNormExpr m)).idealRange (idealHalfBoxEnv box)
  let length := intersectIdealEnclosures original.length bound
  let rawX ← (idealRawComponentExpr 0).idealRange (idealHalfBoxEnv box)
  let rawY ← (idealRawComponentExpr 1).idealRange (idealHalfBoxEnv box)
  let rawZ ← (idealRawComponentExpr 2).idealRange (idealHalfBoxEnv box)
  let x ← rangeDiv rawX length
  let y ← rangeDiv rawY length
  let z ← rangeDiv rawZ length
  some ⟨length,intersectIdealEnclosures original.x x,
    intersectIdealEnclosures original.y y,intersectIdealEnclosures original.z z⟩

theorem correlatedHalfCandidate_sound (box : IdealHalfInputBox) (m : Bits)
    (original out : IdealHalfCellCertificate) (h : correlatedHalfCandidate box m original=some out)
    (ax ay : ℝ) (s c : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,s 0,s 1,s 2,c 0,c 1,c 2] : Fin 8 → ℝ) i))
    (hs : dot s s=1) (hc : dot c c=1) (hz : 0≤s 2+c 2)
    (hl : original.length.Contains (Real.sqrt (dot (idealRawVector ax ay s c) (idealRawVector ax ay s c))))
    (ho : ∀ k, (idealHalfCellBox original k).Contains (normalizedReal (idealRawVector ax ay s c) k)) :
    out.length.Contains (Real.sqrt (dot (idealRawVector ax ay s c) (idealRawVector ax ay s c))) ∧
    ∀ k, (idealHalfCellBox out k).Contains (normalizedReal (idealRawVector ax ay s c) k) := by
  unfold correlatedHalfCandidate at h
  obtain ⟨bound,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rx,hrx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ry,hry,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rz,hrz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz',h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have he : ∀ i, (idealHalfBoxEnv box i).Contains (idealHalfRealEnv ax ay s c i) := fun i => hi _
  have hbound := Expr.idealRange_sound _ _ _ he _ hb
  simp only [Expr.real,correlatedRawNormExpr_real m ax ay s c hs hc hz] at hbound
  have hlength := intersectIdealEnclosures_sound _ _ _ hl hbound
  have hr (k : Fin 3) (r : Enclosure) (hr : (idealRawComponentExpr k.val).idealRange (idealHalfBoxEnv box)=some r) :
      r.Contains (idealRawVector ax ay s c k) := by
    simpa only [idealRawComponentExpr_real] using (Expr.idealRange_sound _ _ _ he _ hr)
  constructor
  · exact hlength
  · intro k
    fin_cases k
    · exact intersectIdealEnclosures_sound _ _ _ (ho 0) (rangeDiv_sound _ _ _ _ _ (hr 0 rx hrx) hlength hx).2
    · exact intersectIdealEnclosures_sound _ _ _ (ho 1) (rangeDiv_sound _ _ _ _ _ (hr 1 ry hry) hlength hy).2
    · exact intersectIdealEnclosures_sound _ _ _ (ho 2) (rangeDiv_sound _ _ _ _ _ (hr 2 rz hrz) hlength hz').2

def refineCorrelatedHalf (box : IdealHalfInputBox) (m : Bits) (original : IdealHalfCellCertificate) : IdealHalfCellCertificate :=
  (correlatedHalfCandidate box m original).getD original

theorem refineCorrelatedHalf_sound (box : IdealHalfInputBox) (m : Bits) (original : IdealHalfCellCertificate)
    (ax ay : ℝ) (s c : Vec)
    (hi : ∀ i, (box i).Contains ((![ax,ay,s 0,s 1,s 2,c 0,c 1,c 2] : Fin 8 → ℝ) i))
    (hs : dot s s=1) (hc : dot c c=1) (hz : 0≤s 2+c 2)
    (hl : original.length.Contains (Real.sqrt (dot (idealRawVector ax ay s c) (idealRawVector ax ay s c))))
    (ho : ∀ k, (idealHalfCellBox original k).Contains (normalizedReal (idealRawVector ax ay s c) k)) :
    ∀ k, (idealHalfCellBox (refineCorrelatedHalf box m original) k).Contains
      (normalizedReal (idealRawVector ax ay s c) k) := by
  unfold refineCorrelatedHalf
  cases h : correlatedHalfCandidate box m original with
  | none => exact ho
  | some out => exact (correlatedHalfCandidate_sound box m original out h ax ay s c hi hs hc hz hl ho).2

structure IdealVndfHalfCellCertificate where
  stretched : StretchedViewCertificate
  cap : IdealCapCellCertificate
  half : IdealHalfCellCertificate

def certifyIdealVndfHalfCell (ax ay : Bits) (view : BitVec3) (a b c d : Rat) : Option IdealVndfHalfCellCertificate := do
  let s ← certifyStretchedView ax ay view
  let cap ← certifyIdealCapCell s.z a b c d
  let half ← certifyIdealHalfCell (idealVndfHalfInputBox ax ay s cap)
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  some ⟨s,cap,refineCorrelatedHalf (idealVndfHalfInputBox ax ay s cap) m half⟩

theorem certifyIdealVndfHalfCell_sound (ax ay : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfHalfCellCertificate) (h : certifyIdealVndfHalfCell ax ay view a b c d=some out)
    (u v : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    ∀ k, (idealHalfCellBox out.half k).Contains (anisotropicCapHalf (value ax) (value ay) view.realVector u v k) := by
  unfold certifyIdealVndfHalfCell at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cap,hcap,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := certifyStretchedView_sources ax ay view s hs
  have hf := stretchedViewInput_finite ax ay view hp.1.1 hp.1.2.1 hp.1.2.2.1
  have hx := (exactProgramBounds_sound _ _ hf _ hp.2.2.1).2.1
  have hy := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.1).2.1
  have hz := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.2.1).2.1
  let sv := normalizedReal (anisoAxes (value ax) (value ay) view.realVector)
  change s.x.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 0) at hx
  change s.y.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 1) at hy
  change s.z.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 2) at hz
  rw [stretchedViewExpr_input_real] at hx hy hz
  have hc := certifyIdealCapCell_stretched ax ay view s hs a b c d cap hcap u v hu hv
  have hi : ∀ i, (idealVndfHalfInputBox ax ay s cap i).Contains
      ((![(value ax:ℝ),(value ay:ℝ),sv 0,sv 1,sv 2,capSample sv u v 0,capSample sv u v 1,capSample sv u v 2] : Fin 8 → ℝ) i) := by
    intro i
    fin_cases i
    · exact ⟨⟨hp.1.1,hp.1.1⟩,le_rfl,le_rfl⟩
    · exact ⟨⟨hp.1.2.1,hp.1.2.1⟩,le_rfl,le_rfl⟩
    · exact hx
    · exact hy
    · exact hz
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  have he := certifyIdealHalfCell_sound _ half hh (value ax) (value ay) sv (capSample sv u v) hi
  have hview : (0:ℝ)<(value view.z:ℝ) := by exact_mod_cast hp.1.2.2.2.2.2
  have hsunit : dot sv sv=1 := stretchedView_unit _ _ _ hview
  have hszpos : 0<sv 2 := stretchedView_z_pos _ _ _ hview
  have hszle := view_z_le_one sv hsunit
  have hdom : 0≤c ∧ c≤d ∧ d≤1 := by
    have hh := hcap
    unfold certifyIdealCapCell at hh
    split_ifs at hh with hd
    exact hd
  have hv0 : (0:ℝ)≤v := (by exact_mod_cast hdom.1 : (0:ℝ)≤c).trans hv.1
  have hv1 : v≤(1:ℝ) := hv.2.trans (by exact_mod_cast hdom.2.2 : (d:ℝ)≤1)
  have hcapz : -1≤capZ (sv 2) v ∧ capZ (sv 2) v≤1 := by
    rw [capZ_eq]
    constructor <;> nlinarith
  have hcunit : dot (capSample sv u v) (capSample sv u v)=1 :=
    capPoint_unit _ _ hcapz.1 hcapz.2
  have hrawz : 0≤sv 2+capSample sv u v 2 := by
    change 0≤sv 2+capZ (sv 2) v
    rw [capZ_eq]
    nlinarith
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  have hrefined := refineCorrelatedHalf_sound _ m half (value ax) (value ay) sv (capSample sv u v)
    hi hsunit hcunit hrawz (certifyIdealHalfCell_length _ half hh _ _ _ _ hi) he
  have heq : idealRawVector (value ax) (value ay) sv (capSample sv u v)=
      anisotropicCapRaw (value ax) (value ay) view.realVector u v := by
    funext k
    fin_cases k <;> simp [idealRawVector,anisotropicCapRaw,capRaw,sv,add_comm]
  rw [heq] at hrefined
  exact hrefined

structure IdealVndfResponseCellCertificate where
  half : IdealVndfHalfCellCertificate
  response : HalfResponseCellCertificate

def certifyIdealVndfResponseCell (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option IdealVndfResponseCellCertificate := do
  let half ← certifyIdealVndfHalfCell ax ay view a b c d
  let response ← certifyHalfResponseCell (idealHalfCellBox half.half) view ax ay eta
  some ⟨half,response⟩

theorem certifyIdealVndfResponseCell_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IdealVndfResponseCellCertificate) (h : certifyIdealVndfResponseCell ax ay eta view a b c d=some out)
    (u v : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    out.response.response.joint.Contains
      (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v)))+
       anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v)))) := by
  unfold certifyIdealVndfResponseCell at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact halfResponseCell_real _ view ax ay eta response hr _
    (certifyIdealVndfHalfCell_sound ax ay view a b c d half hh u v hu hv)

end MtlxSpec.Certified
