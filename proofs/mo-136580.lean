-- Upstream: statements/mo-136580.lean (declaration OMA.S_mo_136580.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_136580
import Mathlib

open OMA.S_mo_136580

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  have hle : Finsupp.single x 2 ≤ c := by
    intro y
    by_cases h : x = y
    · subst h; simpa using hx
    · simp [Finsupp.single_apply, h]
  obtain ⟨d, rfl⟩ : ∃ d, c = d + Finsupp.single x 2 :=
    ⟨c - Finsupp.single x 2, (tsub_add_cancel_of_le hle).symm⟩
  have hf : ∀ s₁ s₂, fire (d + Finsupp.single x 2) x s₁ s₂ =
      d + Finsupp.single (x + s₁) 1 + Finsupp.single (x + s₂) 1 := by
    intro s₁ s₂; simp only [fire, add_tsub_cancel_right]
  have hT : ∀ a b : ℤ →₀ ℕ, totalChips (a + b) = totalChips a + totalChips b := fun a b =>
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hM : ∀ a b : ℤ →₀ ℕ, secondMoment (a + b) = secondMoment a + secondMoment b := fun a b =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  have hT1 : ∀ (y : ℤ) (n : ℕ), totalChips (Finsupp.single y n) = n := fun y n =>
    Finsupp.sum_single_index rfl
  have hM1 : ∀ (y : ℤ) (n : ℕ), secondMoment (Finsupp.single y n) = (n : ℤ) * y ^ 2 := fun y n =>
    Finsupp.sum_single_index (by simp)
  refine ⟨fun s₁ s₂ h₁ h₂ => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [hf, hT, hT1]
    simp only [hf, hM, hM1]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> push_cast <;> ring
  · simp only [hf, hM, hM1]
    push_cast
    ring
