-- Upstream: statements/mo-466697.lean (declaration OMA.S_mo_466697.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_466697
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_466697.main := by
  intro M E _ μ _ _ _ _ d T hT u₀ u v hv hu G hg energy θ θ' D hd hz hm hb
  obtain ⟨C, hC⟩ := hb
  set ν : Measure ℝ := volume.restrict (Ioc 0 T) with hν
  have hu0 : u 0 = u₀ := by
    rw [hu 0 ⟨le_rfl, hT.le⟩]; simp
  have hA : (∫ s in Ioc 0 T, ‖v s‖ ^ 2) = 0 := by
    have h1 := energy 0 ⟨le_rfl, hT.le⟩
    rw [hu0] at h1
    have h2 : 0 ≤ ∫ s in Ioc 0 T, ‖v s‖ ^ 2 := integral_nonneg (fun _ => by positivity)
    linarith
  have hv0 : ∀ᵐ t ∂ν, v t = 0 := by
    have hint : Integrable (fun s => ‖v s‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm hv.1).1 hv
    have := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint).1 hA
    filter_upwards [this] with t ht
    simpa using ht
  have huc : ∀ t ∈ Icc 0 T, u t = u₀ := by
    intro t ht
    rw [hu t ht]
    have : ∫ s in Ioc 0 t, v s = 0 := by
      apply integral_eq_zero_of_ae
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv0
    rw [this, add_zero]
  refine ⟨hv0, huc, ?_⟩
  intro F
  set g : M → ℝ := fun x => ∑ i, ‖G u₀ x i‖ ^ 2 with hgdef
  set h : ℝ × M → ℝ := fun p => -((1 / 2 : ℝ) * g p.2 * θ' p.1 p.2) with hhdef
  have hmem : ∀ᵐ t ∂ν, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have e1 : ∀ᵐ p ∂ν.prod μ, v p.1 = 0 ∧ p.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (hv0.and hmem)
  have e2 : ∀ᵐ p ∂ν.prod μ, (⇑(0 : Lp E 2 μ)) p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_zero E 2 μ)
  have hFh : Function.uncurry F =ᵐ[ν.prod μ] h := by
    filter_upwards [e1, e2] with p hp hp2
    obtain ⟨h1, h2⟩ := hp
    have hu' : u p.1 = u₀ := huc p.1 ⟨h2.1.le, h2.2⟩
    have hvx : (v p.1 : M → E) p.2 = 0 := by rw [h1]; exact hp2
    simp only [Function.uncurry, F, hhdef, hgdef, hvx, hu', norm_zero, inner_zero_left,
      zero_mul, Finset.sum_const_zero, add_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
  have hhm : AEStronglyMeasurable h (ν.prod μ) := by
    have a1 : AEStronglyMeasurable (fun p : ℝ × M => g p.2) (ν.prod μ) :=
      hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have a2 : AEStronglyMeasurable (fun p : ℝ × M => θ' p.1 p.2) (ν.prod μ) :=
      hm.aestronglyMeasurable
    exact ((a1.const_mul (1 / 2 : ℝ)).mul a2).neg
  have hbound : Integrable (fun p : ℝ × M => (1 / 2 * C) * g p.2) (ν.prod μ) :=
    (integrable_const (1 / 2 * C)).mul_prod hg
  have hhint : Integrable h (ν.prod μ) := by
    refine hbound.mono' hhm ?_
    filter_upwards [e1] with p hp
    have hg0 : 0 ≤ g p.2 := Finset.sum_nonneg (fun _ _ => by positivity)
    have hc := hC p.1 hp.2 p.2
    simp only [hhdef, norm_neg, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg hg0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hFint : Integrable (Function.uncurry F) (ν.prod μ) := hhint.congr hFh.symm
  refine ⟨hFint, ?_⟩
  have i1 := integral_prod (Function.uncurry F) hFint
  rw [integral_congr_ae hFh, integral_prod_symm h hhint] at i1
  have i2 : ∀ x, ∫ t, h (t, x) ∂ν = 0 := by
    intro x
    have hii : IntervalIntegrable (fun t => θ' t x) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      refine (integrable_const C).mono' ?_ ?_
      · exact (hm.comp measurable_prodMk_right).aestronglyMeasurable
      · filter_upwards [hmem] with t ht
        simpa [Real.norm_eq_abs] using hC t ht x
    have hftc : ∫ t in (0)..T, θ' t x = θ T x - θ 0 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hT.le] at ht
        exact hd x t ht
      · exact hii
    have : ∫ t, θ' t x ∂ν = 0 := by
      rw [hν, ← intervalIntegral.integral_of_le hT.le, hftc, (hz x).1, (hz x).2, sub_zero]
    simp only [hhdef]
    rw [integral_neg, integral_const_mul, this, mul_zero, neg_zero]
  simp only [i2, integral_zero] at i1
  exact i1.symm
