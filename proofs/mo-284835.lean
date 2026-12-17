-- Upstream: statements/mo-284835.lean (declaration OMA.S_mo_284835.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_284835
import Mathlib

open OMA.S_mo_284835

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284835.main) := by
  intro h
  obtain ⟨α, -, β, -, -, hab⟩ := h (fun α => {α}) (fun α => bddAbove_singleton) Set.univ
    ⟨isClosed_univ, fun α => ⟨α + 1, Set.mem_univ _, Order.lt_add_one_iff.mpr le_rfl⟩⟩
  have : α ∈ ({β} : Set Ordinal) ∩ Set.Iio α := by
    rw [hab]; rfl
  exact lt_irrefl α this.2
