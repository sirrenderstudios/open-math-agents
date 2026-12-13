-- Upstream: statements/mo-394972.lean (declaration OMA.S_mo_394972.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_394972
import Mathlib

open OMA.S_mo_394972

theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact ⟨id, fun X hX => by simpa using hX⟩
  · rintro A B C ⟨F, hF⟩ ⟨K, hK⟩
    exact ⟨K ∘ F, fun X hX => by rw [Set.image_comp]; exact hK _ (hF X hX)⟩
  · rintro A B ⟨F, hF⟩ hA
    have hne : ((fun X : Set (ℕ → ℕ) => Cardinal.mk X) '' A).Nonempty := hA.image _
    obtain ⟨X, hX, hXc⟩ := csInf_mem hne
    have h1 : minCard B ≤ Cardinal.mk (F '' X) := csInf_le' ⟨F '' X, hF X hX, rfl⟩
    calc minCard B ≤ Cardinal.mk (F '' X) := h1
      _ ≤ Cardinal.mk X := Cardinal.mk_image_le
      _ = minCard A := hXc
