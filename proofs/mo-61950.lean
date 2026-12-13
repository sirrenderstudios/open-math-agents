-- Upstream: statements/mo-61950.lean (declaration OMA.S_mo_61950.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_61950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨Module.Finite.of_basis (Module.Basis.ofEquivFun Complex.basisOneI.equivFun), inferInstance, ?_, ⟨fun f => ?_⟩, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro hs
    obtain ⟨x, hx⟩ := hs Complex.I
    have := congrArg Complex.im hx
    simp at this
  · have h1 : f Complex.I * f Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [sq_nonneg (f Complex.I)]
