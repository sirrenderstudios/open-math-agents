-- Upstream: statements/mo-314625.lean (declaration OMA.S_mo_314625.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_314625
import Mathlib

open OMA.S_mo_314625 MeasureTheory Set
open scoped ENNReal

namespace OMA.H314625

theorem null_point (c : ℝ) : ∀ᵐ x ∂leb, (x : BorelInterval).1 ≠ c := by
  change ∀ᵐ x ∂(volume : Measure BorelInterval), x.1 ≠ c
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.Subtype.volume_def]
  rw [comap_subtype_coe_apply measurableSet_Icc]
  refine measure_mono_null ?_ (Real.volume_singleton (a := c))
  rintro _ ⟨x, hx, rfl⟩
  exact hx

end OMA.H314625

open OMA.H314625 in
theorem OMA.solution : type_of% @OMA.S_mo_314625.main := by
  classical
  have hiso : Isometry onInterval := by
    refine AddMonoidHomClass.isometry_of_norm onInterval fun c => ?_
    simp only [onInterval]
    rw [Lp.norm_const _ _ _ (by simp)]
    simp
  refine ⟨hiso, hiso.isClosedEmbedding.isClosed_range, fun c d => rfl, fun χ => ?_, ?_, ?_⟩
  · ext
  · let r : ℝ → Interval → ℝ := fun c x => if (x : BorelInterval).1 = c then c + 1 else c
    have hr : ∀ c, r c =ᵐ[leb] fun _ => c := by
      intro c
      filter_upwards [null_point c] with x hx
      simp only [r]
      exact if_neg hx
    have hint : ∀ c, ∫ x, r c x ∂leb = c := by
      intro c
      rw [integral_congr_ae (hr c)]
      simp
    refine ⟨r, fun c => ⟨?_, ?_⟩, ?_, fun c => ?_⟩
    · refine Measurable.ite ?_ measurable_const measurable_const
      change NullMeasurableSet {x : BorelInterval | x.1 = c} borelVolume
      exact (measurableSet_eq_fun measurable_subtype_coe measurable_const).nullMeasurableSet
    · exact (hr c).trans (Lp.coeFn_const ∞ leb c).symm
    · intro x y hxy
      refine ⟨(x : BorelInterval).1, ?_⟩
      have hne : (y : BorelInterval).1 ≠ (x : BorelInterval).1 := by
        intro h
        exact hxy (Subtype.ext h.symm)
      simp [r, hne]
    · have hc2 : ((onSpectrum c : Lp ℝ ∞ mass) : PUnit.{1} → ℝ) =ᵐ[mass] fun _ => c :=
        Lp.coeFn_const ∞ mass c
      rw [hint c, integral_congr_ae hc2]
      simp
  · rintro ⟨e, he⟩
    have hmeas : AEStronglyMeasurable (fun x : Interval => (x : BorelInterval).1) leb := by
      refine Measurable.aestronglyMeasurable ?_
      change NullMeasurable (fun x : BorelInterval => x.1) borelVolume
      exact measurable_subtype_coe.nullMeasurable
    have hmem : MemLp (fun x : Interval => (x : BorelInterval).1) ∞ leb := by
      refine memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun x => ?_)
      have := (x : BorelInterval).2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]
    let G := hmem.toLp
    let b : ℝ := (e G : PUnit.{1} → ℝ) PUnit.unit
    have hall : e G = onSpectrum b := by
      apply Lp.ext
      have h1 : ((onSpectrum b : Lp ℝ ∞ mass) : PUnit.{1} → ℝ) =ᵐ[mass] fun _ => b :=
        Lp.coeFn_const ∞ mass b
      obtain ⟨x, hx⟩ := h1.exists
      cases x
      refine Filter.Eventually.of_forall fun y => ?_
      cases y
      rw [hx]
    have hG : G = onInterval b := by
      apply e.injective
      rw [hall, he]
    have h1 : (fun x : Interval => (x : BorelInterval).1) =ᵐ[leb] fun _ => b := by
      have := hmem.coeFn_toLp
      refine this.symm.trans ?_
      change (G : Interval → ℝ) =ᵐ[leb] _
      rw [hG]
      exact Lp.coeFn_const ∞ leb b
    have h2 : ∀ᵐ x ∂leb, False := by
      filter_upwards [h1, null_point b] with x hx hx'
      exact hx' hx
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
    exact (IsProbabilityMeasure.ne_zero leb) h2
