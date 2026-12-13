-- Upstream: statements/mo-187855.lean (declaration OMA.S_mo_187855.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_187855
import Mathlib

open OMA.S_mo_187855

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hf2 hg2
  have h3 : deriv (wronskian f g) x = f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    have h := ((hf.hasDerivAt.mul hg2.hasDerivAt).sub (hf2.hasDerivAt.mul hg.hasDerivAt)).deriv
    show deriv (f * deriv g - deriv f * g) x = _
    rw [h]; ring
  refine ⟨by unfold wronskian; ring, by unfold wronskian; ring, h3, ?_⟩
  intro p q h1 h2
  rw [h3]; unfold wronskian
  linear_combination (f x) * h2 - (g x) * h1
