-- Upstream: statements/mo-34766.lean (declaration OMA.S_mo_34766.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_34766
import Mathlib

open OMA.S_mo_34766

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  constructor
  · constructor
    · intro h
      refine ⟨{ toFun := fun p => p.1 * p.2, map_one' := by simp, map_mul' := ?_ }, fun _ => rfl⟩
      intro p q
      show p.1 * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
      rw [mul_assoc, mul_assoc, ← mul_assoc q.1, h q.1 p.2, mul_assoc]
    · rintro ⟨m, hm⟩ x y
      have h := m.map_mul (1, x) (y, 1)
      rw [hm, hm, hm] at h
      simp at h
      exact h.symm
  · constructor
    · intro h
      refine ⟨{ toFun := fun x => x⁻¹, map_one' := inv_one, map_mul' := ?_ }, fun _ => rfl⟩
      intro x y
      show (x * y)⁻¹ = x⁻¹ * y⁻¹
      rw [mul_inv_rev, h]
    · rintro ⟨i, hi⟩ x y
      have h := i.map_mul x⁻¹ y⁻¹
      rw [hi, hi, hi, mul_inv_rev, inv_inv, inv_inv] at h
      exact h.symm
