-- Upstream: statements/mo-418360.lean (declaration OMA.S_mo_418360.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_418360
import Mathlib

open OMA.S_mo_418360

theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h2 h4 q
  have hB2 : B₂ = -(1/3 : ℝ) • jacobi R x := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [h2 i j]
  have hB4 : B₄ = -(1/5 : ℝ) • (B₂ * B₂) - (1/10 : ℝ) • D := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [h4 i j]
  have hs : sharp R R x = (jacobi R x * jacobi R x).trace := by
    simp [sharp, Matrix.trace, Matrix.mul_apply]
  have ht : B₄.trace = -(1/45 : ℝ) * (jacobi R x * jacobi R x).trace - (1/10) * D.trace := by
    rw [hB4, hB2]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    ring
  rw [ht, hs]
  constructor <;> intro h <;> linarith
