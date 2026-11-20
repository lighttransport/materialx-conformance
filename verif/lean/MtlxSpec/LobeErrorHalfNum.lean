import MtlxSpec.LobeErrorHalf
import MtlxSpec.LobeErrorGgx

/-!
Numeric instances of the half-vector error `E` and the resulting end-to-end error of the GGX
`D` term, for the certified table's two IOR directions (`u = 2⁻²⁴`):

* entering `η = 2/3`: `B = 3/2`, `m = 1/2` (`|hraw| ≥ |1 - 1/η|`),
* exiting `η = 3/2`: `B = 2/3`, `m = 1/3`.

`E` is of order `10⁻⁵` (about `350 u`), not the `8 u` assumed in `epsDtotal_alpha_tenth`:
worst-case forward analysis through the normalisation and the dot product is far above the
typical error.  `D` then has a proved relative error of at most `5e-4` for `a² ≥ 1/10`
(`α ≥ 0.32`) and `1.3e-4` for `a² ≥ 1/2`.
-/

namespace MtlxSpec.LobeError

noncomputable abbrev uh : ℝ := (2:ℝ)⁻¹ ^ 24

theorem hE_entering : hE uh (3/2) (1/2) ≤ 21 / 1000000 := by
  unfold hE hEdot hEh hEIv hES hEH2 hESum hE1 errComp uh
  simp only [max_self, max_def]; norm_num

theorem hE_exiting : hE uh (2/3) (1/3) ≤ 18 / 1000000 := by
  unfold hE hEdot hEh hEIv hES hEH2 hESum hE1 errComp uh
  simp only [max_self, max_def]; norm_num

theorem hES_entering : hES uh (3/2) (1/2) < 1 := by
  unfold hES hEH2 hESum hE1 errComp uh
  simp only [max_self, max_def]; norm_num

theorem hES_exiting : hES uh (2/3) (1/3) < 1 := by
  unfold hES hEH2 hESum hE1 errComp uh
  simp only [max_self, max_def]; norm_num

/-- With the proved `E` (entering), `D` has relative error at most `5e-4` for `a² ≥ 1/10`. -/
theorem D_entering_tenth :
    epsDtotal uh (21 / 1000000) (1 / 10) ≤ 5 / 10000 := by
  unfold epsDtotal epsD uh; norm_num

theorem D_entering_half :
    epsDtotal uh (21 / 1000000) (1 / 2) ≤ 13 / 100000 := by
  unfold epsDtotal epsD uh; norm_num

end MtlxSpec.LobeError
