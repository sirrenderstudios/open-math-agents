import OMAStatements.S_mo_147345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hd hp t
  have hdiff : Differentiable ℝ (fun t => ∑ i : Fin n, p t i) :=
    Differentiable.fun_sum (fun i _ => hd i)
  have hder : ∀ x, deriv (fun t => ∑ i : Fin n, p t i) x = 0 := by
    intro x
    rw [deriv_fun_sum (fun i _ => (hd i).differentiableAt)]
    simp only [hp, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hH]
  exact is_const_of_deriv_eq_zero hdiff hder t 0
