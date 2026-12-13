-- Upstream: statements/mo-296699.lean (declaration OMA.S_mo_296699.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_296699
import Mathlib

open OMA.S_mo_296699

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  intro p ℓ _ hp hne
  rw [PadicInt.isUnit_iff]
  by_contra h
  have hlt : ‖((p : ℤ) : PadicInt ℓ)‖ < 1 := by
    rw [Int.cast_natCast]
    exact lt_of_le_of_ne (PadicInt.norm_le_one _) h
  rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
  have hd : ℓ ∣ p := by exact_mod_cast hlt
  exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out hp).mp hd).symm
