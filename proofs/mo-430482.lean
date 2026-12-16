-- Upstream: statements/mo-430482.lean (declaration OMA.S_mo_430482.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_430482
import Mathlib

open OMA.S_mo_430482

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (fun _ => 0) contDiff_const
  let f : ℝ → ℝ := fun x => min |x| 1
  have hfc : Continuous f := continuous_abs.min continuous_const
  have hfb : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, fun x => ?_⟩
    rw [abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
    exact min_le_right _ _
  obtain ⟨u, ⟨h0, hcont, hder⟩, _⟩ := hK f hfc hfb
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have heq : ∀ x, u (1 / 2) x = f x := by
    intro x
    have hc : ContinuousOn (fun s => u s x) (Set.Icc 0 (1 / 2)) := by
      have : ContinuousOn (fun s : ℝ => ((s, x) : ℝ × ℝ)) (Set.Icc 0 (1 / 2)) :=
        (continuous_id.prodMk continuous_const).continuousOn
      refine hcont.comp this ?_
      intro s hs
      exact ⟨⟨hs.1, by linarith [hs.2]⟩, Set.mem_univ _⟩
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun s => u s x) (fun _ => 0)
      (by norm_num : (0 : ℝ) < 1 / 2) hc (fun t ht => by
        have := (hder t ⟨ht.1, by linarith [ht.2]⟩).2 x
        simpa using this)
    have : u (1 / 2) x - u 0 x = 0 := by
      have h2 := hc2.symm
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact h2
      · norm_num at h2
    rw [← h0 x]; linarith
  have hd : ContDiff ℝ 2 (u (1 / 2)) := (hder _ hhalf).1
  have hd2 : DifferentiableAt ℝ f 0 := by
    have := (hd.differentiable (by norm_num)) 0
    have e : u (1 / 2) = f := funext heq
    rwa [e] at this
  have hd3 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    refine hd2.congr_of_eventuallyEq ?_
    have : ∀ᶠ x in nhds (0 : ℝ), |x| < 1 := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))
      exact this
    filter_upwards [this] with x hx
    show |x| = min |x| 1
    exact (min_eq_left hx.le).symm
  exact not_differentiableAt_abs_zero hd3
