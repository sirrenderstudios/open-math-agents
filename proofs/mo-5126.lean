-- Upstream: statements/mo-5126.lean (declaration OMA.S_mo_5126.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_5126
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  refine ⟨fun A R_A B R_B w hA hB => ?_, fun a b c R ha hb => ?_⟩
  · apply TensorProduct.ext'
    intro x y
    have h1 : A (R_A x) = x + w • R_A x := by
      have := LinearMap.congr_fun hA x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at this
      exact sub_eq_iff_eq_add.mp this
    have h2 : B (R_B y) = y - w • R_B y := by
      have := LinearMap.congr_fun hB y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at this
      exact eq_sub_of_add_eq this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  · have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) ha
    have hd : DiffContOnCl ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.ball c R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball c hR.ne']
      intro z hz
      have h0 : z + b ≠ 0 := by
        intro h0
        rw [Metric.mem_closedBall, dist_eq_norm, eq_neg_of_add_eq_zero_left h0] at hz
        linarith
      exact ((differentiableAt_id.add_const b).inv h0).differentiableWithinAt
    have key := hd.circleIntegral_sub_inv_smul (w := a)
      (by rwa [Metric.mem_ball, dist_eq_norm])
    simp only [smul_eq_mul] at key
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [key, inv_mul_cancel_left₀ h2]
