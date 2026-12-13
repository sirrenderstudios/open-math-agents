-- Upstream: statements/mo-65633.lean (declaration OMA.S_mo_65633.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_65633
import Mathlib

open OMA.S_mo_65633

theorem OMA.solution : type_of% @OMA.S_mo_65633.main := by
  intro A _ _ E h1 hpos
  have part2 : ∀ X : A, E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 := by
    intro X
    have e1 : (X - E X • (1 : A)) * (X - E X • (1 : A)) =
        X * X - (2 * E X) • X + (E X * E X) • (1 : A) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
      module
    rw [e1, map_add, map_sub, map_smul, map_smul, h1]
    simp only [smul_eq_mul]
    ring
  refine ⟨fun X Y => ?_, fun X => ⟨part2 X, ?_⟩⟩
  · have h : ∀ t : ℝ, 0 ≤ E (Y * Y) * (t * t) + (2 * E (X * Y)) * t + E (X * X) := by
      intro t
      have hp := hpos (X + t • Y)
      have e1 : (X + t • Y) * (X + t • Y) = X * X + (2 * t) • (X * Y) + (t * t) • (Y * Y) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [mul_comm Y X]
        module
      rw [e1, map_add, map_add, map_smul, map_smul] at hp
      simp only [smul_eq_mul] at hp
      nlinarith
    have := discrim_le_zero h
    simp only [discrim] at this
    nlinarith
  · rw [← part2 X]; exact hpos _
