-- Upstream: statements/mo-233891.lean (declaration OMA.S_mo_233891.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_233891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233891.main :=
  ⟨fun K _ => ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩,
    fun K L₁ L₂ _ _ _ _ _ _ _ => ⟨IsAlgClosure.equiv K L₁ L₂⟩⟩
