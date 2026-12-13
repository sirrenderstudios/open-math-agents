import OMAStatements.S_mo_420545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420545.main := by
  intro H _ h a b
  have h1 : a ⊓ aᶜ = ⊥ := by simp
  refine ⟨h1, ?_, ?_⟩
  · apply le_antisymm _ le_compl_compl
    calc aᶜᶜ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [h a, inf_top_eq]
      _ = (aᶜᶜ ⊓ a) ⊔ (aᶜᶜ ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ a := sup_le inf_le_right (by rw [inf_comm]; simp)
  · apply le_antisymm
    · calc a ⇨ b = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [h a, inf_top_eq]
        _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ _ _
        _ ≤ aᶜ ⊔ b := sup_le (himp_inf_le.trans le_sup_right) (inf_le_right.trans le_sup_left)
    · rw [le_himp_iff, inf_sup_right]
      exact sup_le (by rw [inf_comm, h1]; exact bot_le) inf_le_left
