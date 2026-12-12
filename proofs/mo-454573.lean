-- Upstream: statements/mo-454573.lean (declaration OMA.S_mo_454573.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_454573
import Mathlib

open OMA.S_mo_454573

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV hV'
  have hg : ∀ x, HasDerivAt (gibbs V) (-(deriv V x) * gibbs V x) x := by
    intro x
    have h1 : HasDerivAt V (deriv V x) x := (hV x).hasDerivAt
    have h2 : HasDerivAt (fun x => Real.exp (-V x)) (Real.exp (-V x) * -deriv V x) x := h1.neg.exp
    unfold gibbs
    rw [show -deriv V x * Real.exp (-V x) = Real.exp (-V x) * -deriv V x by ring]
    exact h2
  have hd : ∀ x, deriv (gibbs V) x = -(deriv V x) * gibbs V x := fun x => (hg x).deriv
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hd]; ring
  · have e : deriv (gibbs V) = fun t => -(gibbs V t * deriv V t) := by
      funext t; rw [hd]; ring
    have h3 : deriv (fun t => -(gibbs V t * deriv V t)) x
        = -deriv (fun t => gibbs V t * deriv V t) x := by
      first | exact deriv.fun_neg | exact deriv.neg | simp
    rw [e, h3]; ring
