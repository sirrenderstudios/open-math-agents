-- Upstream: statements/mo-218276.lean (declaration OMA.S_mo_218276.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_218276
import Mathlib

open OMA.S_mo_218276

theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ_P lam mu detS hP hlam hmu hS hprod ζ_PS
  have hpow : ∀ a : ℝ, 0 < a → HasDerivAt (fun s : ℝ => a ^ (-s)) (-Real.log a) 0 := by
    intro a ha
    have h1 := (Real.hasStrictDerivAt_const_rpow ha (-0)).hasDerivAt
    have h2 := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact h2.congr_deriv (by simp)
  have hζ : HasDerivAt ζ_PS
      (deriv ζ_P 0 + ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 := by
    show HasDerivAt (fun s => ζ_P s + ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s))) _ 0
    exact hP.hasDerivAt.add (HasDerivAt.fun_sum fun i _ => (hpow _ (hmu i)).sub (hpow _ (hlam i)))
  have hsum : ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i)) = -Real.log detS := by
    have h1 := Real.log_prod (s := Finset.univ) (f := mu) (fun i _ => (hmu i).ne')
    have h2 := Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hlam i).ne')
    have h3 : Real.log (∏ i, mu i) = Real.log detS + Real.log (∏ i, lam i) := by
      rw [hprod, Real.log_mul hS.ne' (Finset.prod_pos fun i _ => hlam i).ne']
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    linarith
  refine ⟨hζ.differentiableAt, by rw [hζ.deriv, hsum]; ring, ?_⟩
  unfold detZeta
  rw [hζ.deriv, hsum, show -(deriv ζ_P 0 + -Real.log detS) = Real.log detS + -deriv ζ_P 0 by ring,
    Real.exp_add, Real.exp_log hS]
