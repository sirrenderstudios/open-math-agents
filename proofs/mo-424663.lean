import OMAStatements.S_mo_424663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424663.main := by
  intro ψ hc hm h0 Ψ
  have hΨ : ∀ t, Ψ t = ∫ s in (0 : ℝ)..t, ψ s := fun t => rfl
  have hderiv : ∀ t, HasDerivAt Ψ (ψ t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : deriv Ψ = ψ := funext fun t => (hderiv t).deriv
  have hcont : Continuous Ψ := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hdiff : Differentiable ℝ Ψ := fun t => (hderiv t).differentiableAt
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ ψ x := fun x hx => h0 ▸ hm hx
  have hmono : MonotoneOn Ψ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      hdiff.differentiableOn (fun x hx => ?_)
    rw [interior_Ici] at hx
    rw [hd]
    exact hpos x (le_of_lt hx)
  refine ⟨fun t ht => ?_, hmono, ?_, fun t ht => ?_⟩
  · have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    rw [hΨ 0, intervalIntegral.integral_same] at h1
    exact h1
  · refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont.continuousOn
      hdiff.differentiableOn ?_
    rw [hd]
    exact hm.monotoneOn _
  · rw [hΨ t]
    have h1 : ∫ s in (0 : ℝ)..t, ψ s ≤ ∫ s in (0 : ℝ)..t, ψ t :=
      intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
        intervalIntegrable_const (fun x hx => hm hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact h1
