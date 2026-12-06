import MtlxSpec.VndfCapCurvature

/-! Compositional actual first/second derivatives for material curvature.
SPEC: MaterialX.PBRSpec.md L319-350
Reciprocal and sqrt rules retain explicit point-domain conditions. These real
rules do not certify finite execution or a uniform interval by themselves.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure RealSecondJet where
  value : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ

namespace RealSecondJet

def CorrectAt (j : RealSecondJet) (x : ℝ) : Prop :=
  HasDerivAt j.value (j.first x) x ∧ HasDerivAt j.first (j.second x) x

noncomputable def add (f g : RealSecondJet) : RealSecondJet :=
  ⟨fun x => f.value x+g.value x,fun x => f.first x+g.first x,fun x => f.second x+g.second x⟩
noncomputable def neg (f : RealSecondJet) : RealSecondJet :=
  ⟨fun x => -f.value x,fun x => -f.first x,fun x => -f.second x⟩
noncomputable def mul (f g : RealSecondJet) : RealSecondJet :=
  ⟨fun x => f.value x*g.value x,
   fun x => f.first x*g.value x+f.value x*g.first x,
   fun x => f.second x*g.value x+2*f.first x*g.first x+f.value x*g.second x⟩
noncomputable def inv (f : RealSecondJet) : RealSecondJet :=
  ⟨fun x => 1/f.value x,fun x => -f.first x/(f.value x)^2,
   fun x => 2*(f.first x)^2/(f.value x)^3-f.second x/(f.value x)^2⟩
noncomputable def sqrt (f : RealSecondJet) : RealSecondJet :=
  ⟨fun x => Real.sqrt (f.value x),fun x => f.first x/(2*Real.sqrt (f.value x)),
   fun x => f.second x/(2*Real.sqrt (f.value x))-(f.first x)^2/(4*(Real.sqrt (f.value x))^3)⟩

theorem correct_add (f g : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) (hg : g.CorrectAt x) :
    (f.add g).CorrectAt x := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
theorem correct_neg (f : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) :
    f.neg.CorrectAt x := ⟨hf.1.neg,hf.2.neg⟩
theorem correct_mul (f g : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) (hg : g.CorrectAt x) :
    (f.mul g).CorrectAt x := by
  refine ⟨hf.1.mul hg.1,?_⟩
  convert (hf.2.mul hg.1).add (hf.1.mul hg.2) using 1
  · rfl
  · dsimp [mul]
    ring

theorem correct_inv (f : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) (hx : f.value x≠0) :
    f.inv.CorrectAt x := by
  constructor
  · convert (hasDerivAt_const x (1:ℝ)).div hf.1 hx using 1
    · rfl
    · dsimp [inv]
      ring
  · have hd := hf.2.neg.div (hf.1.pow 2) (pow_ne_zero 2 hx)
    convert hd using 1
    · rfl
    · dsimp [inv]
      norm_num only [pow_one]
      field_simp [hx]
      ring

theorem correct_sqrt (f : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) (hx : 0<f.value x) :
    f.sqrt.CorrectAt x := by
  have hr := hf.1.sqrt hx.ne'
  have hroot : Real.sqrt (f.value x)≠0 := (Real.sqrt_pos.mpr hx).ne'
  constructor
  · exact hr
  · have hd := hf.2.div ((hasDerivAt_const x (2:ℝ)).mul hr) (mul_ne_zero (by norm_num) hroot)
    convert hd using 1
    · rfl
    · dsimp [sqrt]
      field_simp [hroot]
      ring

noncomputable def constant (c : ℝ) : RealSecondJet := ⟨fun _ => c,fun _ => 0,fun _ => 0⟩
noncomputable def identity : RealSecondJet := ⟨fun x => x,fun _ => 1,fun _ => 0⟩
noncomputable def capRadius (s : ℝ) : RealSecondJet := ⟨capRadiusReal s,capRadiusFirst s,capRadiusSecond s⟩

theorem correct_constant (c x : ℝ) : (constant c).CorrectAt x :=
  ⟨hasDerivAt_const x c,hasDerivAt_const x 0⟩
theorem correct_identity (x : ℝ) : identity.CorrectAt x :=
  ⟨hasDerivAt_id x,hasDerivAt_const x 1⟩
theorem correct_capRadius (s x : ℝ) (hq : 0<1-(capZ s x)^2) : (capRadius s).CorrectAt x :=
  ⟨capRadiusReal_hasDerivAt s x hq,capRadiusFirst_hasDerivAt s x hq⟩

theorem iteratedDeriv_two_of_eventually_correct (j : RealSecondJet) (x : ℝ)
    (h : ∀ᶠ y in nhds x, j.CorrectAt y) : iteratedDeriv 2 j.value x=j.second x := by
  have he : deriv j.value =ᶠ[nhds x] j.first := h.mono (fun y hy => hy.1.deriv)
  rw [show (2:Nat)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact (h.self_of_nhds.2).deriv

theorem fields_eq_of_eventually_value_eq (f g : RealSecondJet) (x : ℝ)
    (hc : ∀ᶠ t in nhds x, f.CorrectAt t ∧ g.CorrectAt t)
    (he : f.value =ᶠ[nhds x] g.value) :
    f.value x=g.value x ∧ f.first x=g.first x ∧ f.second x=g.second x := by
  have hf : deriv f.value =ᶠ[nhds x] f.first := hc.mono (fun _ ht => ht.1.1.deriv)
  have hg : deriv g.value =ᶠ[nhds x] g.first := hc.mono (fun _ ht => ht.2.1.deriv)
  have hfirst : f.first =ᶠ[nhds x] g.first := hf.symm.trans (he.deriv.trans hg)
  refine ⟨he.self_of_nhds,hfirst.self_of_nhds,?_⟩
  calc
    f.second x = deriv f.first x := hc.self_of_nhds.1.2.deriv.symm
    _ = deriv g.first x := hfirst.deriv_eq
    _ = g.second x := hc.self_of_nhds.2.2.deriv

end RealSecondJet
end MtlxSpec.Certified
