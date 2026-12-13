import OMAStatements.S_mo_324789
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  refine ⟨⟨dualTensorHomEquiv k V V, fun φ v w => ?_⟩, ?_⟩
  · show dualTensorHom k V V (φ ⊗ₜ[k] v) w = φ w • v
    rfl
  · refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    simp only [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, Module.finrank_linearMap]
