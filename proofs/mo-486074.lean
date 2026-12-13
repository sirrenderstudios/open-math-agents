import OMAStatements.S_mo_486074
import Mathlib

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  refine ⟨?_, fun b => ⟨?_, fun h => ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩⟩⟩
  · intro s₁ s₂ h
    cases s₁
    cases s₂
    dsimp only at h
    cases h
    rfl
  · rintro ⟨s, rfl⟩
    exact s.symmetry
