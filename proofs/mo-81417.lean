-- Upstream: statements/mo-81417.lean (declaration OMA.S_mo_81417.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_81417
import Mathlib

open OMA.S_mo_81417

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  dsimp only
  refine ⟨?_, ?_, fun a b c d hg => ⟨?_, ?_, ⟨c, by simp⟩⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN']
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hN']
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring
  · simp only [Matrix.det_fin_two_of] at hg ⊢
    linear_combination hg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring
