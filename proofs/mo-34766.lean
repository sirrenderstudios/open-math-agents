-- Upstream: statements/mo-34766.lean (declaration OMA.S_mo_34766.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_34766
import Mathlib

open OMA.S_mo_34766

theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  refine ⟨⟨fun h => ?_, fun ⟨m, hm⟩ x y => ?_⟩, ⟨fun h => ?_, fun ⟨i, hi⟩ x y => ?_⟩⟩
  · refine ⟨{ toFun := fun p => p.1 * p.2, map_one' := by simp, map_mul' := ?_ }, fun p => rfl⟩
    intro p q
    show p.1 * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
    rw [mul_assoc, ← mul_assoc q.1, h q.1 p.2, mul_assoc p.2 q.1, ← mul_assoc]
  · have h1 := m.map_mul (x, 1) (1, y)
    have h2 := m.map_mul (1, y) (x, 1)
    simp only [Prod.mk_mul_mk, mul_one, one_mul] at h1 h2
    simpa [hm] using h1.symm.trans h2
  · refine ⟨{ toFun := fun x => x⁻¹, map_one' := inv_one, map_mul' := ?_ }, fun x => rfl⟩
    intro a b
    rw [mul_inv_rev]
    exact h _ _
  · have := i.map_mul x⁻¹ y⁻¹
    rw [hi, hi, hi, mul_inv_rev] at this
    simpa using this.symm
