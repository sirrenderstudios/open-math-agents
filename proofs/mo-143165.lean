-- Upstream: statements/mo-143165.lean (declaration OMA.S_mo_143165.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_143165
import Mathlib

open OMA.S_mo_143165

theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  refine ⟨fun R _ => ⟨fun f g => ?_, fun r f => ?_, fun f g => ?_, fun n => ?_⟩, fun R _ _ _ f => ⟨fun h => ⟨PowerSeries.constantCoeff f, ?_⟩, ?_⟩⟩
  · ext n; simp [thetaOp, mul_add]
  · ext n; simp [thetaOp, mul_left_comm]
  · ext n
    simp only [thetaOp, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain hp' : p.1 + p.2 = n := by simpa using hp
    rw [← hp']; push_cast; ring
  · ext m; by_cases hm : m = n <;> simp [thetaOp, PowerSeries.coeff_X_pow, hm]
  · ext n
    rcases n with _ | n
    · simp
    · have := congrArg (PowerSeries.coeff (n + 1)) h
      simp [thetaOp] at this
      have h2 := this.resolve_left (Nat.cast_add_one_ne_zero n)
      simpa [PowerSeries.coeff_C] using h2
  · rintro ⟨c, rfl⟩; ext n; rcases n with _ | n <;> simp [thetaOp, PowerSeries.coeff_C]
