-- Upstream: statements/mo-227849.lean (declaration OMA.S_mo_227849.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_227849
import Mathlib

namespace OMA.P227849

theorem main_proof :
    ∀ (α : Type*) [LinearOrder α] [Countable α], Nonempty (α ↪o ℚ) := by
  intro α _ _
  exact Order.embedding_from_countable_to_dense α ℚ

end OMA.P227849

theorem OMA.solution : type_of% @OMA.S_mo_227849.main := OMA.P227849.main_proof
