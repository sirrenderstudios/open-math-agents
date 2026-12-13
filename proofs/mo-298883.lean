-- Upstream: statements/mo-298883.lean (declaration OMA.S_mo_298883.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_298883
import Mathlib

open OMA.S_mo_298883

theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  constructor
  · intro A _ x d h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        have e : d * x ^ (n + 1 + 1) - x ^ (n + 1 + 1) * d =
            (d * x ^ (n + 1) - x ^ (n + 1) * d) * x + x ^ (n + 1) * (d * x - x * d) := by
          rw [pow_succ x (n + 1)]
          noncomm_ring
        rw [e, ih, h]
        push_cast
        rw [pow_succ x n]
        simp only [mul_one, add_mul, one_mul, mul_assoc]
    · simp only [fourierSwap]
      rw [← h]
      noncomm_ring
    · simp [fourierSwap, Function.iterate_succ]
  · intro R _
    apply LinearMap.ext
    intro p
    simp [mulX, Polynomial.derivative_mul]
