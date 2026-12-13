import OMAStatements.S_mo_431153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro T t σ hts f g f' g' hf hg
  unfold OMA.S_mo_431153.HasDeltaDerivAt at *
  by_cases h : t < σ
  · rw [if_pos h] at hf hg
    rw [if_pos h, if_pos h, if_pos h]
    have hne : σ - t ≠ 0 := sub_ne_zero.2 (ne_of_gt h)
    subst hf
    subst hg
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      ring
  · have hσ : σ = t := le_antisymm (not_lt.1 h) hts
    subst hσ
    rw [if_neg h] at hf hg
    rw [if_neg h, if_neg h, if_neg h]
    refine ⟨hf.add hg, hf.mul hg, ?_⟩
    have h3 := hf.mul hg
    have e : f σ * g' + f' * g σ = f' * g σ + f σ * g' := by ring
    rw [e]
    exact h3
