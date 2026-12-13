-- Upstream: statements/mo-198958.lean (declaration OMA.S_mo_198958.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_198958
import Mathlib

open OMA.S_mo_198958

theorem OMA.solution : type_of% @OMA.S_mo_198958.main := by
  intro A B _ _ _
  refine ⟨Algebra.TensorProduct.lmul' A, Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight,
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (AlgHom.id A _) (fun _ _ => Commute.all _ _),
    Algebra.TensorProduct.map (AlgHom.id A B) (Algebra.TensorProduct.lmul' A), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b₁ b₂; simp
  · intro b₁ b₂; simp
  · intro b₁ b₂ b₃; simp [Algebra.TensorProduct.tmul_mul_tmul]
  · intro b₁ b₂ b₃; simp
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · apply Algebra.TensorProduct.ext'
    intro b₁ b₂
    simp
  · intro b; simp
