-- Upstream: statements/mo-392144.lean (declaration OMA.S_mo_392144.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_392144
import Mathlib

open OMA.S_mo_392144

theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  have hz := z.im_pos
  have hw := w.im_pos
  have h1 : Real.cosh (dist z w) = 1 + 2 * (‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (4 * z.im * w.im)) := by
    rw [UpperHalfPlane.cosh_dist, Complex.dist_eq]
    ring
  refine ⟨h1, ?_⟩
  have hinv : (matOfUpper w)⁻¹ = !![1 / w.im, -w.re / w.im; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matOfUpper, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [h1, hinv]
  simp [frobNormSq, matOfUpper, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring
