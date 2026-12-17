-- Upstream: statements/mo-94901.lean (declaration OMA.S_mo_94901.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_94901
import Mathlib

open OMA.S_mo_94901

theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K _ k n m x a t ha
  have h2 : ∀ i : Fin n, completeCoordinates k x a t (some (.inl i)) /
      completeCoordinates k x a t none = x i := by
    intro i
    simp only [completeCoordinates]
    field_simp
  refine ⟨ha, h2, ?_⟩
  apply le_antisymm
  · unfold chartField
    rw [Subfield.closure_le]
    rintro y (hy | ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · rcases j with i | j
      · show _ ∈ _; dsimp only; rw [h2 i]
        exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      · simp only [completeCoordinates]
        exact Subfield.div_mem _ (t j).2 a.2
  · unfold chartField
    rw [Subfield.closure_le]
    rintro y (hy | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · rw [← h2 i]
      exact Subfield.subset_closure (Or.inr ⟨.inl i, rfl⟩)
