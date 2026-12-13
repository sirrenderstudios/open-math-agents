import OMAStatements.S_mo_291318
import Mathlib

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_291318.main := by
  intro n U hU
  have part1 : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → Matrix.mulVec U v = μ • v → ‖μ‖ = 1 := by
    intro μ v hv hμ
    have hvv : star v ⬝ᵥ v ≠ 0 := by
      intro h0
      exact hv (dotProduct_star_self_eq_zero.1 h0)
    have e : star v ⬝ᵥ v = (star μ * μ) * (star v ⬝ᵥ v) := by
      calc star v ⬝ᵥ v = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by rw [hU, one_mulVec]
        _ = star v ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v)) := by rw [mulVec_mulVec]
        _ = (star v ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v) := by rw [dotProduct_mulVec]
        _ = star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by rw [star_mulVec]
        _ = star (μ • v) ⬝ᵥ (μ • v) := by rw [hμ]
        _ = (star μ * μ) * (star v ⬝ᵥ v) := by
          simp [smul_dotProduct, dotProduct_smul]; ring
    have h1 : star μ * μ = 1 := by
      have : (star μ * μ) * (star v ⬝ᵥ v) = 1 * (star v ⬝ᵥ v) := by rw [one_mul]; exact e.symm
      exact mul_right_cancel₀ hvv this
    have h2 : (‖μ‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.conj_mul' μ]; exact h1
    have h3 : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg μ]
  refine ⟨part1, fun z hz => ?_⟩
  obtain ⟨v, hv, hzv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  rw [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hzv
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hv
    rw [hzv]; simp
  have hUv : U *ᵥ v = z⁻¹ • v := by
    have h4 : z⁻¹ • v = z⁻¹ • (z • U *ᵥ v) := congrArg (fun w => z⁻¹ • w) hzv
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul] at h4
    exact h4.symm
  have := part1 z⁻¹ v hv hUv
  rw [norm_inv] at this
  simpa using congrArg (fun t : ℝ => t⁻¹) this
