-- Upstream: statements/mo-437651.lean (declaration OMA.S_mo_437651.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_437651
import Mathlib

open OMA.S_mo_437651

theorem OMA.solution : type_of% @OMA.S_mo_437651.main := by
  intro R _
  refine ⟨fun s => is_noetherian_subring_closure _ s.finite_toSet,
    fun s₁ s₂ => (Subring.closure_union _ _).symm, ?_⟩
  exact eq_top_iff.2 fun x _ =>
    (le_iSup (fun s : Finset R => Subring.closure (s : Set R)) {x})
      (Subring.subset_closure (by simp))
