import OMAStatements.S_mo_384363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384363.main := by
  intro M m₁ m₂ e₁ e₂ h₁ h₂ hd
  have u₁ : EckmannHilton.IsUnital m₁ e₁ :=
    { left_id := fun x => (h₁ x).1, right_id := fun x => (h₁ x).2 }
  have u₂ : EckmannHilton.IsUnital m₂ e₂ :=
    { left_id := fun x => (h₂ x).1, right_id := fun x => (h₂ x).2 }
  have he := EckmannHilton.one u₁ u₂ hd
  have hm := EckmannHilton.mul u₁ u₂ hd
  refine ⟨he, hm, ?_, ?_⟩
  · intro a b
    rw [hm]
    exact (EckmannHilton.mul_comm u₁ u₂ hd).comm a b
  · intro a b c
    rw [hm]
    exact (EckmannHilton.mul_assoc u₁ u₂ hd).assoc a b c
