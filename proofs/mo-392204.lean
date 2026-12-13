import OMAStatements.S_mo_392204
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392204.main := by
  intro d α hα hαd
  have hs : 0 < d + 2 - α := by linarith
  refine ⟨fun β => ⟨fun h => by linarith, fun h => by linarith⟩, hs, ?_, fun h => ?_⟩
  · intro M C γ hM hC h
    have hkey : ∀ lam : ℝ, 0 < lam → lam ^ (d - (d + 2 - α) * γ) ≤ C / M := by
      intro lam hlam
      have h1 := h lam hlam
      rw [← Real.rpow_mul hlam.le] at h1
      have e1 : -(d + 2 - α) * -γ = (d + 2 - α) * γ := by ring
      rw [e1] at h1
      have hpos : 0 < lam ^ ((d + 2 - α) * γ) := Real.rpow_pos_of_pos hlam _
      rw [Real.rpow_sub hlam, div_le_div_iff₀ hpos hM]
      linarith [mul_comm (lam ^ d) M]
    by_contra hne
    have he : d - (d + 2 - α) * γ ≠ 0 := by
      intro h0
      apply hne
      field_simp
      linarith
    have hB : 0 < C / M + 1 := by positivity
    have h2 := hkey ((C / M + 1) ^ (1 / (d - (d + 2 - α) * γ))) (Real.rpow_pos_of_pos hB _)
    rw [← Real.rpow_mul hB.le, one_div, inv_mul_cancel₀ he, Real.rpow_one] at h2
    linarith
  · rw [h]
    have : d + 2 - 2 = d := by ring
    rw [this]
    exact div_self (by linarith)
