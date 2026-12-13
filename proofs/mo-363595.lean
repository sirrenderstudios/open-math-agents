-- Upstream: statements/mo-363595.lean (declaration OMA.S_mo_363595.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_363595
import Mathlib

open OMA.S_mo_363595

theorem OMA.solution : type_of% @OMA.S_mo_363595.main := by
  intro R _ M _ _ d
  constructor
  · intro h n
    refine ⟨LinearMap.range_le_ker_iff.1 (h n).ge, ?_⟩
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
    exact (h n).le
  · intro h n
    obtain ⟨h1, h2⟩ := h n
    rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at h2
    exact le_antisymm h2 (LinearMap.range_le_ker_iff.2 h1)
