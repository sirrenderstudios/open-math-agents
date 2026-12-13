import OMAStatements.S_mo_320652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro m v e n
  have key : ∀ f : Fin (m + 1) → ℝ, ∑ i, (f (i + 1) - f i) = 0 := fun f => by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) f
  refine ⟨fun i => by simp only [n, e]; ring, fun i => by simp only [n, e]; ring, ?_, ?_⟩
  · simp only [n]
    exact key (fun i => (v i).2)
  · simp only [n]
    rw [Finset.sum_neg_distrib, key (fun i => (v i).1), neg_zero]
