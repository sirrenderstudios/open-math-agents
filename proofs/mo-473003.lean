-- Upstream: statements/mo-473003.lean (declaration OMA.S_mo_473003.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_473003
import Mathlib

open OMA.S_mo_473003

theorem OMA.solution : type_of% @OMA.S_mo_473003.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun s t => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [matA, Matrix.det_fin_two, ← Real.exp_add]
  · simp only [matB, Matrix.det_fin_two_of]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  · simp only [matK, Matrix.det_fin_two_of]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [matA, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.exp_add, mul_comm]
  · simp only [matB, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cosh_add, Real.sinh_add] <;> ring
  · simp only [matK, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp only [genA, genB, genK, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · simp only [genA, genB, genK, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · simp only [genA, genB, genK, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
