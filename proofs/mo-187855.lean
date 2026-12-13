-- Upstream: statements/mo-187855.lean (declaration OMA.S_mo_187855.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_187855
import Mathlib

open OMA.S_mo_187855

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hf' hg'
  have hd : deriv (wronskian f g) x = f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    have h1 : HasDerivAt (fun y => f y * deriv g y) (deriv f x * deriv g x + f x * deriv (deriv g) x) x :=
      hf.hasDerivAt.mul hg'.hasDerivAt
    have h2 : HasDerivAt (fun y => deriv f y * g y) (deriv (deriv f) x * g x + deriv f x * deriv g x) x :=
      hf'.hasDerivAt.mul hg.hasDerivAt
    have h3 : HasDerivAt (wronskian f g) ((deriv f x * deriv g x + f x * deriv (deriv g) x) -
        (deriv (deriv f) x * g x + deriv f x * deriv g x)) x := h1.sub h2
    rw [h3.deriv]
    ring
  refine ⟨by simp only [wronskian]; ring, by simp only [wronskian]; ring, hd, ?_⟩
  intro p q e1 e2
  rw [hd]
  simp only [wronskian]
  linear_combination f x * e2 - g x * e1
