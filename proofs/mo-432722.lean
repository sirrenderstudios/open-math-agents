import OMAStatements.S_mo_432722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have h1 : OMA.S_mo_432722.doubleTransposition ≠ 1 := by
    unfold OMA.S_mo_432722.doubleTransposition; decide
  have h2 : OMA.S_mo_432722.doubleTransposition * OMA.S_mo_432722.doubleTransposition = 1 := by
    unfold OMA.S_mo_432722.doubleTransposition; decide
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : orderOf OMA.S_mo_432722.doubleTransposition = 2 :=
    orderOf_eq_prime (by rw [pow_two]; exact h2) h1
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold OMA.S_mo_432722.doubleTransposition
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  · rw [Nat.card_zpowers, h3]
