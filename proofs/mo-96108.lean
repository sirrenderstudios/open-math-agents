import OMAStatements.S_mo_96108
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96108.main) := by
  intro h
  obtain ⟨U, hU, hne⟩ := h ℕ (pure 0) inferInstance
  have hmem : ({0} : Set ℕ) ∈ (U : Filter ℕ) := hU (by simp)
  apply hne 0
  have : U = pure 0 := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton 0) hmem |>.elim
    (fun x hx => by obtain ⟨hx0, rfl⟩ := hx; simp at hx0; subst hx0; rfl)
  rw [this]; rfl
