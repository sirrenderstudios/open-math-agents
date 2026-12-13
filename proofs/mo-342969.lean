import OMAStatements.S_mo_342969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw P
  have hP : ∀ A : Set X, MeasurableSet A →
      P A = ∑' j, w j * A.indicator (1 : X → ENNReal) (θ j) := by
    intro A hA
    show MeasureTheory.Measure.sum (fun j => w j • MeasureTheory.Measure.dirac (θ j)) A = _
    rw [MeasureTheory.Measure.sum_apply _ hA]
    refine tsum_congr fun j => ?_
    rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply' _ hA, smul_eq_mul]
  refine ⟨⟨?_⟩, hP⟩
  rw [hP _ MeasurableSet.univ]
  simpa using hw
