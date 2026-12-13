import OMAStatements.S_mo_476597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r n => r n n + 1, ?_, fun r i hEq => ?_⟩
  · refine continuous_pi fun n => ?_
    have h1 : Continuous fun r : ℕ → ℕ → ℕ => r n n :=
      (continuous_apply n).comp (continuous_apply n)
    exact (continuous_of_discreteTopology (f := fun k : ℕ => k + 1)).comp h1
  · have := congrFun hEq i
    simp at this
