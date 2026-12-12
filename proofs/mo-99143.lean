-- Upstream: statements/mo-99143.lean (declaration OMA.S_mo_99143.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_99143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99143.main :=
  ⟨fun R M _ _ _ p q h hp => Module.mem_support_mono h hp,
    fun R M _ _ _ _ => ⟨Module.support_eq_zeroLocus, Module.isClosed_support⟩⟩
