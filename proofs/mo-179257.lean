-- Upstream: statements/mo-179257.lean (declaration OMA.S_mo_179257.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_179257
import Mathlib

open OMA.S_mo_179257

theorem OMA.solution : type_of% @OMA.S_mo_179257.main := by
  intro A _ U I
  simp only [I, nullSeqIdeal]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro f hf g hg
    simp only [Set.mem_setOf_eq] at *
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_add_le (f n) (g n)) ?_
    simpa using hf.add hg
  · intro f hf
    simpa [Set.mem_setOf_eq] using hf
  · intro g f hf
    simp only [Set.mem_setOf_eq] at *
    constructor
    · refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_mul_le (g n) (f n)).trans
        (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm n) (norm_nonneg _))) ?_
      simpa using hf.const_mul ‖g‖
    · refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_mul_le (f n) (g n)).trans
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm n) (norm_nonneg _))) ?_
      simpa using hf.mul_const ‖g‖
  · refine isClosed_of_closure_subset fun f hf => ?_
    simp only [Set.mem_setOf_eq]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
    simp only [Set.mem_setOf_eq] at hg
    have hg' := (Metric.tendsto_nhds.1 hg) (ε / 2) (half_pos hε)
    filter_upwards [hg'] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
    have h1 : ‖f n - g n‖ ≤ dist f g := by
      rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist n
    calc ‖f n‖ = ‖(f n - g n) + g n‖ := by rw [sub_add_cancel]
    _ ≤ ‖f n - g n‖ + ‖g n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε
