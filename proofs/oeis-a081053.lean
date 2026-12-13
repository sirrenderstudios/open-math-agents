-- Upstream: statements/oeis-a081053.lean (declaration OMA.S_oeis_a081053.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_oeis_a081053
import Mathlib

namespace OMA.P_oeis_a081053

set_option maxRecDepth 100000 in
theorem main_proof : type_of% @OMA.S_oeis_a081053.main := by
  have key : ∀ k ∈ Finset.Icc 1 108, ((∃ p ∈ Finset.range 11, p.Prime ∧ p ^ 2 ≤ k ∧ (k - p ^ 2).Prime) ↔
      k ∈ OMA.S_oeis_a081053.terms) := by
    decide
  intro k hk
  rw [← key k hk]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    simp only [Finset.mem_Icc] at hk
    refine ⟨p, ?_, hp, by omega, by simpa using hq⟩
    rw [Finset.mem_range]
    by_contra h
    have := Nat.pow_le_pow_left (not_lt.mp h) 2
    omega
  · rintro ⟨p, -, hp, hle, hq⟩
    exact ⟨p, k - p ^ 2, hp, hq, by omega⟩

end OMA.P_oeis_a081053

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := OMA.P_oeis_a081053.main_proof
