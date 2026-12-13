-- Upstream: statements/mo-158406.lean (declaration OMA.S_mo_158406.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_158406
import Mathlib

open OMA.S_mo_158406

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  have key : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B],
      (∀ s : Set A, IsClosed s ↔ s = Set.univ ∨ s.Finite) →
      (∀ s : Set B, IsClosed s ↔ s = Set.univ ∨ s.Finite) → ∀ e : A ≃ B, Continuous e := by
    intro A B _ _ hA hB e
    rw [continuous_iff_isClosed]
    intro s hs
    rw [hA]
    rcases (hB s).mp hs with rfl | hf
    · left
      rfl
    · right
      exact hf.preimage e.injective.injOn
  intro X Y _ _ hX hY e
  exact ⟨{ toEquiv := e, continuous_toFun := key X Y hX hY e, continuous_invFun := key Y X hY hX e.symm }, rfl⟩
