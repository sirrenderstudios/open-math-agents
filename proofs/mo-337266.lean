import OMAStatements.S_mo_337266
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  intro X _ _ x μ ν _ _ t ht0 ht1 h
  have key : ∀ (m : Measure X) [IsProbabilityMeasure m], m {x}ᶜ = 0 → m = Measure.dirac x := by
    intro m _ hm
    ext s hs
    by_cases hxs : x ∈ s
    · rw [Measure.dirac_apply_of_mem hxs]
      have h1 : m sᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hxs)) hm
      have h2 := prob_add_prob_compl (μ := m) hs
      rw [h1, add_zero] at h2
      exact h2
    · have h1 : m s = 0 := measure_mono_null (Set.subset_compl_singleton_iff.2 hxs) hm
      rw [h1, Measure.dirac_apply' _ hs]
      simp [hxs]
  have hsum : t * μ {x}ᶜ + (1 - t) * ν {x}ᶜ = 0 := by
    have h0 := congrArg (fun m : Measure X => m {x}ᶜ) h
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h0
    rw [← h0, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
    simp
  rw [add_eq_zero, mul_eq_zero, mul_eq_zero] at hsum
  exact ⟨key μ (hsum.1.resolve_left ht0.ne'),
    key ν (hsum.2.resolve_left (tsub_pos_iff_lt.2 ht1).ne')⟩
