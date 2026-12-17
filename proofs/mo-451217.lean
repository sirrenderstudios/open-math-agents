-- Upstream: statements/mo-451217.lean (declaration OMA.S_mo_451217.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_451217
import Mathlib

open OMA.S_mo_451217

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_451217.main := by
  intro Ω _ μ n γ hγ X hX hind hlaw a
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  set f : (Fin (n + 1) → ℝ) → ENNReal :=
    fun x => ENNReal.ofReal (∏ i, cauchyPDFReal 0 γ (x i)) with hf
  have hfm : Measurable f := by
    simp only [hf]; fun_prop
  have hpi : Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity f := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
    have hint : Integrable (fun x : Fin (n + 1) → ℝ => ∏ i, cauchyPDFReal 0 γ (x i))
        (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
      Integrable.fintype_prod (fun i => (integrable_cauchyPDFReal 0).integrableOn)
    rw [hf, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
        (cauchyPDF_pos 0 hγ0 (x i)).le)]
    rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => (cauchyPDF_pos 0 hγ0 x).le)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [cauchyMeasure_of_scale_ne_zero 0 hγ0, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
        (Filter.Eventually.of_forall fun x => (cauchyPDF_pos 0 hγ0 x).le)]
    rfl
  have hXm : Measurable (fun ω i => X i ω) := measurable_pi_lambda _ hX
  have hmap : μ.map (fun ω i => X i ω) =
      Measure.pi (fun _ : Fin (n + 1) => cauchyMeasure 0 γ) := by
    rw [hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)]
    simp only [hlaw]
  have hbm : MeasurableSet (below (m := n + 1) a) := by
    have : below (m := n + 1) a = ⋂ k, {x | partialSum x k ≤ a} := by
      ext x; simp [below]
    rw [this]
    refine MeasurableSet.iInter fun k => measurableSet_le ?_ measurable_const
    unfold partialSum
    fun_prop
  have hset : {ω | runningMax (fun i => X i ω) ≤ a} =
      (fun ω i => X i ω) ⁻¹' below (m := n + 1) a := by
    ext ω
    simp [runningMax, below, Finset.sup'_le_iff]
  rw [hset, measureReal_def, ← Measure.map_apply hXm hbm, hmap, hpi,
    withDensity_apply _ hbm, hf,
    ← ofReal_integral_eq_lintegral_ofReal, ENNReal.toReal_ofReal]
  · exact integral_nonneg fun x => Finset.prod_nonneg fun i _ =>
      (cauchyPDF_pos 0 hγ0 (x i)).le
  · have := Integrable.fintype_prod (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
      (fun _ => integrable_cauchyPDFReal (0 : ℝ) (γ := γ))
    rw [← volume_pi] at this
    exact this.integrableOn
  · exact Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      (cauchyPDF_pos 0 hγ0 (x i)).le
