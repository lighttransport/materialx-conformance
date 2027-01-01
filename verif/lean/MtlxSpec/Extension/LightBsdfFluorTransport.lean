import MtlxSpec.Extension.LightBsdfFilmOutput
import MtlxSpec.Extension.LightBsdfSpectral

/-! EXT-SUPPORT: EXT-004 — indirect fluorescent paths. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- SPEC: LightRT pathtrace_spec.c fluor_sample. Five-nm cell weights
use the midpoint excitation times the directional cosine lobe. -/
def excitationPdf (mid : Fin 80 → ℚ) (i : Fin 80) :=
  5 * mid i / (5 * ∑ j, 5 * mid j)

theorem excitation_normalized (mid : Fin 80 → ℚ) (ht : 0 < ∑ j, 5 * mid j) :
    ∑ i, 5 * excitationPdf mid i = 1 := by
  unfold excitationPdf
  rw [← mul_sum, ← sum_div]
  field_simp

/-- SPEC: LightRT spectral.glsl vksp_fluor_sample. A rejected event has
zero throughput. The branch probability divides the continuation. -/
def fluorWeight (y exc dir density emission branch : ℚ) :=
  if dir > 0 ∧ density > 0 ∧ branch > 0 ∧ exc > 0 then
    y * exc / (dir * density) * emission / branch
  else 0

-- Exact one-cell estimator identity, including the zero-excitation case.
-- A zero-probability cell must also have zero excitation at the sample.
theorem fluor_cancel (y exc dir density emission branch : ℚ)
    (hd : 0 < dir) (hb : 0 < branch) (he : 0 ≤ exc) (hs : 0 < exc → 0 < density) :
    branch * dir * density * fluorWeight y exc dir density emission branch =
      y * emission * exc := by
  rcases he.eq_or_lt with h|h
  · subst exc; simp [fluorWeight]
  have hp := hs h
  rw [fluorWeight, ite_eq_left ⟨hd,hp,hb,h⟩]
  field_simp

theorem fluor_budget (y exc dir density branch : ℚ) (em : Fin 400 → ℚ)
    (hn : ∑ i, em i = 1) (hd : 0 < dir) (hb : 0 < branch)
    (he : 0 ≤ exc) (hs : 0 < exc → 0 < density) (hy : y ≤ 1) :
    ∑ i, branch * dir * density * fluorWeight y exc dir density (em i) branch ≤ exc := by
  simp_rw [fluor_cancel _ _ _ _ _ _ hd hb he hs]
  rw [← sum_mul, ← mul_sum, hn, mul_one]
  exact mul_le_of_le_one_left he hy

/-- SPEC: LightRT pathtrace_spec.c and trace_materialx_path.comp.
The CPU multiplies before branch division. GLSL divides first.
The observer wavelength remains fixed while the incident one changes. -/
def fluorLane (vk : Bool) (throughput weight emission branch : B)
    (observer incident : ℚ) :=
  let factor := if vk then emission.mul (weight.divide branch)
                else (weight.mul emission).divide branch
  (throughput.mul factor, observer, incident)

theorem fluorLane_ok (vk : Bool) {t w e p : B} {T W E P : ℝ}
    (ht : t.covers T) (hw : w.covers W) (he : e.covers E) (hp : p.covers P)
    (hb : p.e < p.v) (obs nm : ℚ) :
    let a := fluorLane vk t w e p obs nm
    a.1.covers (T*(W*E/P)) ∧ a.2 = (obs,nm) := by
  refine ⟨ht.mul ?_,rfl⟩
  cases vk
  · exact (hw.mul he).divide hp hb
  · rw [show W*E/P = E*(W/P) by ring]
    exact he.mul (hw.divide hp hb)

theorem fluor_sample_ok {y a d l : B} {Y A D L : ℝ}
    (hy : y.covers Y) (ha : a.covers A) (hd : d.covers D) (hl : l.covers L)
    (h : (d.mul l).e < (d.mul l).v) :
    ((y.mul a).divide (d.mul l)).covers (Y*A/(D*L)) :=
  (hy.mul ha).divide (hd.mul hl) h

end MtlxSpec.Extension.LightBsdfFilm.F32
