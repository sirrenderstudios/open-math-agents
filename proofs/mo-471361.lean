-- Upstream: statements/mo-471361.lean (declaration OMA.S_mo_471361.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_471361
import Mathlib

open OMA.S_mo_471361

namespace SB471361

theorem fwd {K : Type*} [Field K] (a b c d e : K) :
    SquareForm a b c d e → Test a b c d e := by
  rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hx : x = 0
  · subst hx
    right
    exact ⟨by ring, by ring, by ring⟩
  · left
    exact ⟨pow_ne_zero 2 hx, by ring, by ring⟩

theorem bwd {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (a b c d e : K) :
    Test a b c d e → SquareForm a b c d e := by
  rintro (⟨ha, hd, he⟩ | ⟨rfl, rfl, h⟩)
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    subst hx
    have hx0 : x ≠ 0 := by rintro rfl; exact ha (by ring)
    have h8 : (8 : K) * (x ^ 2) ^ 2 ≠ 0 := by simp [hx0]
    have h64 : (64 : K) * (x ^ 2) ^ 3 ≠ 0 := by simp [hx0]
    refine ⟨x, b / (2 * x), (c - (b / (2 * x)) ^ 2) / (2 * x), rfl, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp <;> ring
    · have key : 2 * (b / (2 * x)) * ((c - (b / (2 * x)) ^ 2) / (2 * x)) =
          b * (4 * x ^ 2 * c - b ^ 2) / (8 * (x ^ 2) ^ 2) := by
        field_simp <;> ring
      rw [key, eq_div_iff h8]
      linear_combination hd
    · have key : ((c - (b / (2 * x)) ^ 2) / (2 * x)) ^ 2 =
          (4 * x ^ 2 * c - b ^ 2) ^ 2 / (64 * (x ^ 2) ^ 3) := by
        field_simp <;> ring
      rw [key, eq_div_iff h64]
      linear_combination he
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    subst hy
    by_cases hy0 : y = 0
    · subst hy0
      have hd : d = 0 := by
        have : d ^ 2 = 0 := by rw [h]; ring
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      subst hd
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq e two_pos
      exact ⟨0, 0, z, by ring, by ring, by ring, by ring, hz.symm⟩
    · refine ⟨0, y, d / (2 * y), by ring, by ring, by ring, ?_, ?_⟩
      · field_simp
      · have h4 : (4 : K) * y ^ 2 ≠ 0 := by simp [hy0]
        have key : (d / (2 * y)) ^ 2 = d ^ 2 / (4 * y ^ 2) := by
          field_simp <;> ring
        rw [key, eq_div_iff h4]
        linear_combination -h

end SB471361

open SB471361 in
theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  exact ⟨fwd a b c d e, bwd a b c d e⟩
