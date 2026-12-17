-- Upstream: statements/mo-424900.lean (declaration OMA.S_mo_424900.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_424900
import Mathlib

open OMA.S_mo_424900

theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  intro α β r
  have h1 : ∀ (A : Set α) (B : Set β), B ⊆ perpR r A ↔ A ⊆ perpL r B := by
    intro A B
    exact ⟨fun h a ha b hb => h hb a ha, fun h b hb a ha => h ha b hb⟩
  have h2 : ∀ A : Set α, A ⊆ perpL r (perpR r A) := fun A => (h1 A _).mp le_rfl
  have h3 : ∀ B : Set β, B ⊆ perpR r (perpL r B) := fun B => (h1 _ B).mpr le_rfl
  have h4 : ∀ A A' : Set α, A ⊆ A' → perpR r A' ⊆ perpR r A :=
    fun A A' h b hb a ha => hb a (h ha)
  exact ⟨h1, h2, h3, h4, fun A => le_antisymm (h4 _ _ (h2 A)) (h3 _)⟩
