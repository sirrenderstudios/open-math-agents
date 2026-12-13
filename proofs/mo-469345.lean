-- Upstream: statements/mo-469345.lean (declaration OMA.S_mo_469345.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_469345
import Mathlib

open OMA.S_mo_469345

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  refine ⟨{ toFun := fun p => (p.1, p.1⁻¹ * p.2), invFun := fun p => (p.1, p.1 * p.2), left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, fun _ _ => rfl, ?_⟩
  · intro p
    simp
  · intro p
    simp
  · intro p q
    refine Prod.ext rfl ?_
    show (p.1 * q.1)⁻¹ * (p.2 * q.2) = p.1⁻¹ * p.2 * (q.1⁻¹ * q.2)
    rw [mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · intro h g g'
    refine Prod.ext rfl ?_
    show ((h : G) * g)⁻¹ * ((h : G) * g') = g⁻¹ * g'
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
