-- Upstream: statements/mo-319960.lean (declaration OMA.S_mo_319960.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_319960
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X _ μ K f hK hf hK2 hf2 hI hT
  have hfL : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).2 hf2
  have e : ∀ (g k : X → ℝ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ),
      ∫ a, @inner ℝ ℝ _ (hg.toLp g a) (hk.toLp k a) ∂μ = ∫ a, g a * k a ∂μ := by
    intro g k hg hk
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with a h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hpt : ∀ x, (∫ y, K x y * f y ∂μ) ^ 2 ≤
      (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) := by
    intro x
    have hKL : MemLp (K x) 2 μ := (memLp_two_iff_integrable_sq (hK x)).2 (hK2 x)
    have h := real_inner_mul_inner_self_le hKL.toLp hfL.toLp
    simp only [MeasureTheory.L2.inner_def] at h
    rw [e _ _ hKL hfL, e _ _ hKL hKL, e _ _ hfL hfL] at h
    simpa [sq] using h
  have hB : Integrable (fun x => (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ)) μ :=
    hI.mul_const _
  have hS : Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ :=
    hB.mono' (hT.pow 2) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨hS, ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hS hB hpt
