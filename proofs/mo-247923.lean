-- Upstream: statements/mo-247923.lean (declaration OMA.S_mo_247923.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_247923
import Mathlib

open OMA.S_mo_247923

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  refine ⟨fun p hp hs => ?_, fun p q hp hq hpq hqp z => ?_⟩
  · dsimp only
    refine ⟨by simp, fun z w => ?_, fun z hz => ?_⟩
    · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hp]
      module
    · have hc : (star z - 1) + (z - 1) + (star z - 1) * (z - 1) = 0 := by linear_combination hz
      have e1 : star (1 + (z - 1) • p) = 1 + (star z - 1) • p := by
        simp [star_add, star_smul, hs]
      rw [e1]
      constructor
      · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_add, hp]
        refine Eq.trans (b := 1 + ((star z - 1) + (z - 1) + (star z - 1) * (z - 1)) • p) (by module) ?_
        rw [hc, zero_smul, add_zero]
      · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_add, hp]
        refine Eq.trans (b := 1 + ((star z - 1) + (z - 1) + (star z - 1) * (z - 1)) • p) (by module) ?_
        rw [hc, zero_smul, add_zero]
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hpq]
    module
