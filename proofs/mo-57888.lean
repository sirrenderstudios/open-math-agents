-- Upstream: statements/mo-57888.lean (declaration OMA.S_mo_57888.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_57888
import Mathlib

open OMA.S_mo_57888 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  have hU : (U.1)ᴴ * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').1 U.2
  change star (U.1 *ᵥ v i) ⬝ᵥ (U.1 *ᵥ v j) = star (v i) ⬝ᵥ v j
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
