-- Upstream: statements/mo-454573.lean (declaration OMA.S_mo_454573.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_454573
import Mathlib

open OMA.S_mo_454573

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV hV'
  have hg : ∀ x, HasDerivAt (gibbs V) (Real.exp (-V x) * -deriv V x) x := fun x =>
    ((hV x).hasDerivAt.neg).exp
  have e : deriv (gibbs V) = fun t => -(gibbs V t * deriv V t) := by
    funext t
    rw [(hg t).deriv]
    simp only [gibbs]
    ring
  constructor
  · intro x
    rw [(hg x).deriv]
    simp only [gibbs]
    ring
  · intro x
    rw [e]
    first
      | rw [deriv.fun_neg]
      | rw [deriv.neg]
    exact add_neg_cancel _
