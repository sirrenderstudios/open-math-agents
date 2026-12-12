-- Upstream: statements/mo-90909.lean (declaration OMA.S_mo_90909.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_90909
import Mathlib

open OMA.S_mo_90909

theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hS δ hδ0 hδ1
  have hset : truncBall S δ = Metric.closedBall (0 : H) 1 ∩ ⋂ a ∈ S, {x : H | |@inner ℝ _ _ x a| ≤ 1 - δ} := by
    ext x
    simp [truncBall]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy s t hs ht hst
    simp only [truncBall, Set.mem_setOf_eq] at hx hy ⊢
    refine ⟨?_, fun a ha => ?_⟩
    · calc ‖s • x + t • y‖ ≤ ‖s • x‖ + ‖t • y‖ := norm_add_le _ _
        _ = s * ‖x‖ + t * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        _ ≤ s * 1 + t * 1 := by gcongr; exacts [hx.1, hy.1]
        _ = 1 := by rw [mul_one, mul_one, hst]
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc |s * @inner ℝ _ _ x a + t * @inner ℝ _ _ y a| ≤ |s * @inner ℝ _ _ x a| + |t * @inner ℝ _ _ y a| := abs_add_le _ _
        _ = s * |@inner ℝ _ _ x a| + t * |@inner ℝ _ _ y a| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * (1 - δ) + t * (1 - δ) := by gcongr; exacts [hx.2 a ha, hy.2 a ha]
        _ = 1 - δ := by rw [← add_mul, hst, one_mul]
  · intro x hx
    simp only [truncBall, Set.mem_setOf_eq] at hx ⊢
    exact ⟨by rw [norm_neg]; exact hx.1, fun a ha => by rw [inner_neg_left, abs_neg]; exact hx.2 a ha⟩
  · rw [hset]
    exact Metric.isClosed_closedBall.inter (isClosed_biInter fun a _ => isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const)
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    simp only [truncBall, Set.mem_setOf_eq]
    refine ⟨by linarith, fun a ha => ?_⟩
    calc |@inner ℝ _ _ x a| ≤ ‖x‖ * ‖a‖ := abs_real_inner_le_norm x a
      _ = ‖x‖ := by rw [hS a ha, mul_one]
      _ ≤ 1 - δ := hx
  · intro x hx
    simp only [truncBall, Set.mem_setOf_eq] at hx
    rw [mem_closedBall_zero_iff]
    exact hx.1
