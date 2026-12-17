-- Upstream: statements/mo-87132.lean (declaration OMA.S_mo_87132.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_87132
import Mathlib

open OMA.S_mo_87132

theorem OMA.solution : type_of% @OMA.S_mo_87132.main := by
  intro k _ V _ _ _ Z B ⟨e⟩
  let e2 : (Z ⧸ B) ≃ₗ[k] Polynomial k :=
    e.trans ((TensorProduct.lid (Polynomial k) (Polynomial k)).restrictScalars k)
  have : FiniteDimensional k (Polynomial k) := LinearEquiv.finiteDimensional e2
  exact Polynomial.not_finite this
