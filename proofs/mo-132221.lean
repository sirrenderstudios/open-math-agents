-- Upstream: statements/mo-132221.lean (declaration OMA.S_mo_132221.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_132221
import Mathlib

open OMA.S_mo_132221

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X _ P _ act
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp [transferOp]
  · intro f hf x
    exact MeasureTheory.integral_nonneg fun g => hf _
  · intro f C hC hf x
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := P) (f := fun g => f (act g x)) (C := C)
      (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact hf _)
    simpa [transferOp] using h
  · intro f₁ f₂ a b x i1 i2
    show ∫ g, (a * f₁ (act g x) + b * f₂ (act g x)) ∂P = a * ∫ g, f₁ (act g x) ∂P + b * ∫ g, f₂ (act g x) ∂P
    rw [MeasureTheory.integral_add (i1.const_mul a) (i2.const_mul b), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
