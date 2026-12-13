import OMAStatements.S_mo_345980
import Mathlib

open OMA.S_mo_345980

theorem OMA.solution : type_of% @OMA.S_mo_345980.main := by
  intro G _ P Y _
  have hR : Equivalence (balancedRel G P Y) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨g, y⟩
      exact ⟨1, by simp, by simp⟩
    · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
      exact ⟨p⁻¹, by rw [← h1]; simp, by rw [h2]; simp⟩
    · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨g₃, y₃⟩ ⟨p, h1, h2⟩ ⟨p', h3, h4⟩
      exact ⟨p * p', by rw [← h3, ← h1]; simp [mul_assoc], by rw [h2, h4, mul_smul]⟩
  refine ⟨hR, fun g => Quotient.lift
    (fun x => Quotient.mk (Setoid.mk (balancedRel G P Y) hR) (g * x.1, x.2)) ?_, ?_, ?_, ?_⟩
  · rintro ⟨g₁, y₁⟩ ⟨g₂, y₂⟩ ⟨p, h1, h2⟩
    exact Quotient.sound ⟨p, by rw [mul_assoc, h1], h2⟩
  · intro g g' y
    rfl
  · intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨g, y⟩
    show Quotient.mk _ (1 * g, y) = Quotient.mk _ (g, y)
    rw [one_mul]
  · intro g₁ g₂ q
    refine Quotient.inductionOn q ?_
    rintro ⟨g, y⟩
    show Quotient.mk _ (g₁ * g₂ * g, y) = Quotient.mk _ (g₁ * (g₂ * g), y)
    rw [mul_assoc]
