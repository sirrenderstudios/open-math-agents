-- Upstream: statements/mo-237222.lean (declaration OMA.S_mo_237222.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237222
import Mathlib

open OMA.S_mo_237222

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f V
  refine ⟨?_, fun h => ?_⟩
  · have : V = ⋂ i, (fun x => MvPolynomial.eval x (f i)) ⁻¹' Set.Ici 0 := by ext; simp [V]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (MvPolynomial.continuous_eval _)
  · intro x hx y hy a b ha hb hab
    simp only [V, Set.mem_setOf_eq] at hx hy ⊢
    intro i
    obtain ⟨c, w, hf⟩ := h i
    have hx' := hx i
    have hy' := hy i
    simp only [hf, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hx' hy' ⊢
    have e1 : ∑ j, w j * (a * x j + b * y j) = a * ∑ j, w j * x j + b * ∑ j, w j * y j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg ha hx', mul_nonneg hb hy']
