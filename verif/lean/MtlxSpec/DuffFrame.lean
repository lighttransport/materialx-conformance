import MtlxSpec.MicrofacetTransport

/-! Exact Duff frame identities, including the defect for a near-unit normal.
The finite operation schedule and its checked native use are separate. -/
namespace MtlxSpec.Transport
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

noncomputable def duffA (s z : ℝ) : ℝ := -1/(s+z)
noncomputable def duffT (s : ℝ) (n : Vec) : Vec :=
  ![1+s*n 0*n 0*duffA s (n 2),s*(n 0*n 1*duffA s (n 2)),-s*n 0]
noncomputable def duffB (s : ℝ) (n : Vec) : Vec :=
  ![n 0*n 1*duffA s (n 2),s+n 1*n 1*duffA s (n 2),-n 1]
noncomputable def duffWorld (s : ℝ) (n d : Vec) : Vec :=
  fun i => duffT s n i*d 0+duffB s n i*d 1+n i*d 2

theorem duff_gram (s : ℝ) (n : Vec) (hs : s^2=1) (hd : s+n 2≠0) :
    dot (duffT s n) (duffT s n)=1+(n 0)^2*(duffA s (n 2))^2*(dot n n-1) ∧
    dot (duffB s n) (duffB s n)=1+(n 1)^2*(duffA s (n 2))^2*(dot n n-1) ∧
    dot (duffT s n) (duffB s n)=s*n 0*n 1*(duffA s (n 2))^2*(dot n n-1) ∧
    dot (duffT s n) n=s*n 0*duffA s (n 2)*(dot n n-1) ∧
    dot (duffB s n) n=n 1*duffA s (n 2)*(dot n n-1) := by
  rcases (sq_eq_one_iff.mp hs) with rfl | rfl
  all_goals
    dsimp [dot,duffT,duffB,duffA]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp [hd] <;> ring

theorem duffWorld_norm_defect (s : ℝ) (n d : Vec) (hs : s^2=1) (hd : s+n 2≠0) :
    dot (duffWorld s n d) (duffWorld s n d)-dot d d=
      (dot n n-1)*(n 0*duffA s (n 2)*d 0+s*n 1*duffA s (n 2)*d 1+s*d 2)^2 := by
  have he : dot (duffWorld s n d) (duffWorld s n d)=
      (d 0)^2*dot (duffT s n) (duffT s n)+(d 1)^2*dot (duffB s n) (duffB s n)+
      (d 2)^2*dot n n+2*d 0*d 1*dot (duffT s n) (duffB s n)+
      2*d 0*d 2*dot (duffT s n) n+2*d 1*d 2*dot (duffB s n) n := by
    simp only [duffWorld,dot];ring
  have hg := duff_gram s n hs hd
  rw [he,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp only [dot] <;> ring

theorem duffWorld_normal_defect (s : ℝ) (n d : Vec) (hs : s^2=1) (hd : s+n 2≠0) :
    dot (duffWorld s n d) n-d 2=
      (dot n n-1)*(s*n 0*duffA s (n 2)*d 0+n 1*duffA s (n 2)*d 1+d 2) := by
  have he : dot (duffWorld s n d) n=
      d 0*dot (duffT s n) n+d 1*dot (duffB s n) n+d 2*dot n n := by
    simp only [duffWorld,dot];ring
  have hg := duff_gram s n hs hd
  rw [he,hg.2.2.2.1,hg.2.2.2.2]
  ring

theorem duffWorld_unit_isometry (s : ℝ) (n d : Vec) (hs : s^2=1)
    (hd : s+n 2≠0) (hn : dot n n=1) :
    dot (duffWorld s n d) (duffWorld s n d)=dot d d ∧ dot (duffWorld s n d) n=d 2 := by
  have hnorm := duffWorld_norm_defect s n d hs hd
  have hdot := duffWorld_normal_defect s n d hs hd
  rw [hn] at hnorm hdot
  constructor <;> linarith

end MtlxSpec.Transport
