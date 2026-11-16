import MtlxSpec.CapCoordinateJetBounds
import MtlxSpec.PositiveNormalizedJet

/-! Checked vector normalization of actual second-order coordinate jets.
SPEC: MaterialX.PBRSpec.md L319-350
A positive whole-box squared-length lower bound is required. Uncertain or
singular normalization rejects; no finite numerical reserve is asserted.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

abbrev RealVectorJet := Fin 3 → RealSecondJet
abbrev VectorJetBox := Fin 3 → SecondJetBox

noncomputable def vectorNormSquaredJet (f : RealVectorJet) : RealSecondJet :=
  ((f 0).mul (f 0)).add ((f 1).mul (f 1)) |>.add ((f 2).mul (f 2))
noncomputable def normalizedVectorJets (f : RealVectorJet) (k : Fin 3) : RealSecondJet :=
  (f k).mul (vectorNormSquaredJet f).sqrt.inv

theorem vectorNormSquaredJet_value (f : RealVectorJet) (x : ℝ) :
    (vectorNormSquaredJet f).value x=dot (fun k => (f k).value x) (fun k => (f k).value x) := by
  rfl

theorem normalizedVectorJets_value (f : RealVectorJet) (x : ℝ) (k : Fin 3) :
    (normalizedVectorJets f k).value x=normalizedReal (fun k => (f k).value x) k := by
  simp [normalizedVectorJets,RealSecondJet.mul,RealSecondJet.inv,RealSecondJet.sqrt,
    vectorNormSquaredJet_value,normalizedReal,div_eq_mul_inv]

theorem vectorNormSquaredJet_correct (f : RealVectorJet) (x : ℝ) (hf : ∀ k, (f k).CorrectAt x) :
    (vectorNormSquaredJet f).CorrectAt x :=
  RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_add _ _ x (RealSecondJet.correct_mul _ _ x (hf 0) (hf 0))
      (RealSecondJet.correct_mul _ _ x (hf 1) (hf 1)))
    (RealSecondJet.correct_mul _ _ x (hf 2) (hf 2))

theorem normalizedVectorJets_correct (f : RealVectorJet) (x : ℝ) (hf : ∀ k, (f k).CorrectAt x)
    (hq : 0<(vectorNormSquaredJet f).value x) (k : Fin 3) : (normalizedVectorJets f k).CorrectAt x :=
  RealSecondJet.correct_mul _ _ x (hf k)
    (RealSecondJet.correct_inv _ _ (RealSecondJet.correct_sqrt _ _ (vectorNormSquaredJet_correct f x hf) hq)
      (Real.sqrt_pos.mpr hq).ne')

def jetSquareExpressions : SecondJetExpressions :=
  ⟨exprSquare (.var 0),
   .add (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)),
   .add (.add (.mul (.var 2) (.var 0)) (.mul (.mul exprTwo (.var 1)) (.var 1))) (.mul (.var 0) (.var 2))⟩
def secondJetSquareBounds (a : SecondJetBox) : Option SecondJetBox :=
  evaluateSecondJetBox jetSquareExpressions (secondJetBoxEnv a a)

theorem secondJetSquareBounds_sound (a out : SecondJetBox) (h : secondJetSquareBounds a=some out)
    (f : RealSecondJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt (f.mul f) x := by
  have he := evaluateSecondJetBox_sound _ _ _ (secondJetBoxEnv_contains a a f f x ha ha) out h
  simpa [SecondJetBox.ContainsAt,jetSquareExpressions,Expr.real,secondJetRealEnv,RealSecondJet.mul,exprTwo_real,exprSquare] using he

structure NormalizeJetCertificate where
  normSquared : SecondJetBox
  components : VectorJetBox

def certifyNormalizeJets (box : VectorJetBox) : Option NormalizeJetCertificate := do
  let xx ← secondJetSquareBounds (box 0)
  let yy ← secondJetSquareBounds (box 1)
  let zz ← secondJetSquareBounds (box 2)
  let xy ← secondJetAddBounds xx yy
  let q ← secondJetAddBounds xy zz
  if 0<value q.value.lower then do
    let length ← secondJetSqrtBounds q
    let inverse ← secondJetInvBounds length
    let x ← secondJetMulBounds (box 0) inverse
    let y ← secondJetMulBounds (box 1) inverse
    let z ← secondJetMulBounds (box 2) inverse
    some ⟨q,![refinePositiveNormalizedJet (box 1).value (box 2).value (box 0).value x,
      refinePositiveNormalizedJet (box 0).value (box 2).value (box 1).value y,
      refinePositiveNormalizedJet (box 0).value (box 1).value (box 2).value z]⟩
  else none

set_option maxHeartbeats 300000 in
theorem certifyNormalizeJets_sound (box : VectorJetBox) (out : NormalizeJetCertificate)
    (h : certifyNormalizeJets box=some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ k, (box k).ContainsAt (f k) x) :
    0<(vectorNormSquaredJet f).value x ∧
    ∀ k, (out.components k).ContainsAt (normalizedVectorJets f k) x := by
  unfold certifyNormalizeJets at h
  obtain ⟨xx,hxx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy,hyy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz,hzz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy,hxy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨q,hq,h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse,hi,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨xo,hxo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨yo,hyo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨zo,hzo,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hx := secondJetSquareBounds_sound _ _ hxx _ x (hb 0)
    have hy := secondJetSquareBounds_sound _ _ hyy _ x (hb 1)
    have hz := secondJetSquareBounds_sound _ _ hzz _ x (hb 2)
    have hxy := secondJetAddBounds_sound _ _ _ hxy _ _ x hx hy
    have hq := secondJetAddBounds_sound _ _ _ hq _ _ x hxy hz
    have hl := secondJetSqrtBounds_sound _ _ hl _ x hq
    have hi := secondJetInvBounds_sound _ _ hi _ x hl
    have hpositive : 0<(vectorNormSquaredJet f).value x := by
      have hlo : (0:ℝ)<(value q.value.lower:ℝ) := by exact_mod_cast hp
      exact hlo.trans_le hq.1.2.1
    refine ⟨hpositive,?_⟩
    intro k
    fin_cases k
    · have hc : xo.ContainsAt (normalizedVectorJets f 0) x :=
        secondJetMulBounds_sound _ _ _ hxo _ _ x (hb 0) hi
      have he : (normalizedVectorJets f 0).value x=
          (f 0).value x/Real.sqrt ((f 1).value x^2+(f 2).value x^2+(f 0).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 1).value (box 2).value (box 0).value
        xo (normalizedVectorJets f 0) x ((f 1).value x) ((f 2).value x) ((f 0).value x)
        hc (hb 1).1 (hb 2).1 (hb 0).1 he
    · have hc : yo.ContainsAt (normalizedVectorJets f 1) x :=
        secondJetMulBounds_sound _ _ _ hyo _ _ x (hb 1) hi
      have he : (normalizedVectorJets f 1).value x=
          (f 1).value x/Real.sqrt ((f 0).value x^2+(f 2).value x^2+(f 1).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 0).value (box 2).value (box 1).value
        yo (normalizedVectorJets f 1) x ((f 0).value x) ((f 2).value x) ((f 1).value x)
        hc (hb 0).1 (hb 2).1 (hb 1).1 he
    · have hc : zo.ContainsAt (normalizedVectorJets f 2) x :=
        secondJetMulBounds_sound _ _ _ hzo _ _ x (hb 2) hi
      have he : (normalizedVectorJets f 2).value x=
          (f 2).value x/Real.sqrt ((f 0).value x^2+(f 1).value x^2+(f 2).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 0).value (box 1).value (box 2).value
        zo (normalizedVectorJets f 2) x ((f 0).value x) ((f 1).value x) ((f 2).value x)
        hc (hb 0).1 (hb 1).1 (hb 2).1 he
  next hp => cases h

theorem normalizedVectorJets_eventually_correct (f : RealVectorJet) (x : ℝ)
    (hf : ∀ᶠ t in nhds x, ∀ k, (f k).CorrectAt t)
    (hq : 0<(vectorNormSquaredJet f).value x) :
    ∀ᶠ t in nhds x, ∀ k, (normalizedVectorJets f k).CorrectAt t := by
  have hcont := (vectorNormSquaredJet_correct f x hf.self_of_nhds).1.continuousAt
  have hpos : ∀ᶠ t in nhds x, 0<(vectorNormSquaredJet f).value t := hcont.eventually (lt_mem_nhds hq)
  filter_upwards [hf,hpos] with t hft hpt
  exact normalizedVectorJets_correct f t hft hpt

theorem certifyNormalizeJets_second (box : VectorJetBox) (out : NormalizeJetCertificate)
    (h : certifyNormalizeJets box=some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ k, (box k).ContainsAt (f k) x)
    (hf : ∀ᶠ t in nhds x, ∀ k, (f k).CorrectAt t) :
    ∀ k, (out.components k).second.Contains
      (iteratedDeriv 2 (fun t => normalizedReal (fun i => (f i).value t) k) x) := by
  have hs := certifyNormalizeJets_sound box out h f x hb
  have hn := normalizedVectorJets_eventually_correct f x hf hs.1
  intro k
  have he : (normalizedVectorJets f k).value=(fun t => normalizedReal (fun i => (f i).value t) k) :=
    funext (fun t => normalizedVectorJets_value f t k)
  rw [← he,RealSecondJet.iteratedDeriv_two_of_eventually_correct _ _ (hn.mono (fun t ht => ht k))]
  exact (hs.2 k).2.2

def certifyNormalizeJetsUsingNorm (box : VectorJetBox) (q : SecondJetBox) : Option NormalizeJetCertificate := do
  if 0<value q.value.lower then do
    let length ← secondJetSqrtBounds q
    let inverse ← secondJetInvBounds length
    let x ← secondJetMulBounds (box 0) inverse
    let y ← secondJetMulBounds (box 1) inverse
    let z ← secondJetMulBounds (box 2) inverse
    some ⟨q,![refinePositiveNormalizedJet (box 1).value (box 2).value (box 0).value x,
      refinePositiveNormalizedJet (box 0).value (box 2).value (box 1).value y,
      refinePositiveNormalizedJet (box 0).value (box 1).value (box 2).value z]⟩
  else none

set_option maxHeartbeats 300000 in
theorem certifyNormalizeJetsUsingNorm_sound (box : VectorJetBox) (q : SecondJetBox) (out : NormalizeJetCertificate)
    (h : certifyNormalizeJetsUsingNorm box q=some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ k, (box k).ContainsAt (f k) x)
    (hq : q.ContainsAt (vectorNormSquaredJet f) x) :
    0<(vectorNormSquaredJet f).value x ∧
    ∀ k, (out.components k).ContainsAt (normalizedVectorJets f k) x := by
  unfold certifyNormalizeJetsUsingNorm at h
  split at h
  next hp =>
    obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse,hi,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨xo,hxo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨yo,hyo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨zo,hzo,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hl := secondJetSqrtBounds_sound _ _ hl _ x hq
    have hi := secondJetInvBounds_sound _ _ hi _ x hl
    have hpositive : 0<(vectorNormSquaredJet f).value x := by
      have hlo : (0:ℝ)<(value q.value.lower:ℝ) := by exact_mod_cast hp
      exact hlo.trans_le hq.1.2.1
    refine ⟨hpositive,?_⟩
    intro k
    fin_cases k
    · have hc : xo.ContainsAt (normalizedVectorJets f 0) x :=
        secondJetMulBounds_sound _ _ _ hxo _ _ x (hb 0) hi
      have he : (normalizedVectorJets f 0).value x=
          (f 0).value x/Real.sqrt ((f 1).value x^2+(f 2).value x^2+(f 0).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 1).value (box 2).value (box 0).value
        xo (normalizedVectorJets f 0) x ((f 1).value x) ((f 2).value x) ((f 0).value x)
        hc (hb 1).1 (hb 2).1 (hb 0).1 he
    · have hc : yo.ContainsAt (normalizedVectorJets f 1) x :=
        secondJetMulBounds_sound _ _ _ hyo _ _ x (hb 1) hi
      have he : (normalizedVectorJets f 1).value x=
          (f 1).value x/Real.sqrt ((f 0).value x^2+(f 2).value x^2+(f 1).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 0).value (box 2).value (box 1).value
        yo (normalizedVectorJets f 1) x ((f 0).value x) ((f 2).value x) ((f 1).value x)
        hc (hb 0).1 (hb 2).1 (hb 1).1 he
    · have hc : zo.ContainsAt (normalizedVectorJets f 2) x :=
        secondJetMulBounds_sound _ _ _ hzo _ _ x (hb 2) hi
      have he : (normalizedVectorJets f 2).value x=
          (f 2).value x/Real.sqrt ((f 0).value x^2+(f 1).value x^2+(f 2).value x^2) := by
        rw [normalizedVectorJets_value]
        simp only [normalizedReal,dot,pow_two,add_comm,add_left_comm,add_assoc]
      exact refinePositiveNormalizedJet_sound (box 0).value (box 1).value (box 2).value
        zo (normalizedVectorJets f 2) x ((f 0).value x) ((f 1).value x) ((f 2).value x)
        hc (hb 0).1 (hb 1).1 (hb 2).1 he
  next hp => cases h

theorem certifyNormalizeJets_norm_sound (box : VectorJetBox) (out : NormalizeJetCertificate)
    (h : certifyNormalizeJets box=some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ k, (box k).ContainsAt (f k) x) :
    out.normSquared.ContainsAt (vectorNormSquaredJet f) x := by
  unfold certifyNormalizeJets at h
  obtain ⟨xx,hxx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy,hyy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz,hzz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy,hxy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨q,hq,h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse,hi,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨xo,hxo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨yo,hyo,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨zo,hzo,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    have hx := secondJetSquareBounds_sound _ _ hxx _ x (hb 0)
    have hy := secondJetSquareBounds_sound _ _ hyy _ x (hb 1)
    have hz := secondJetSquareBounds_sound _ _ hzz _ x (hb 2)
    have hxy := secondJetAddBounds_sound _ _ _ hxy _ _ x hx hy
    have hq := secondJetAddBounds_sound _ _ _ hq _ _ x hxy hz
    exact hq
  next hp => cases h

end MtlxSpec.Certified
