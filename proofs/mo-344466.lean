-- Upstream: statements/mo-344466.lean (declaration OMA.S_mo_344466.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_344466
import Mathlib

open OMA.S_mo_344466

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro h
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2))
      (volume : Measure (ℝ × ℝ)) :=
    (integrable_exp_neg_mul_sq one_pos).mul_prod (integrable_exp_neg_mul_sq one_pos)
  have hI : Integrable (fun z : ℂ => ‖(1 : ℂ)‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) volume := by
    rw [← Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding] at hG
    refine hG.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply, norm_one, one_pow,
      one_mul]
    rw [← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have hB : InBargmannSpace (fun _ : ℂ => (1 : ℂ)) :=
    ⟨analyticOnNhd_const, hI⟩
  have hS : SolvesHermite 0 (fun _ : ℂ => (1 : ℂ)) := by
    intro z
    simp
  have := congrFun (h 0 _ hB hS) 0
  simp at this
