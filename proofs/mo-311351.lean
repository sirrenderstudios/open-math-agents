import OMAStatements.S_mo_311351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  intro R _ p _ _
  refine ⟨by rw [sub_pow_char, one_pow], fun n => by rw [sub_pow_char_pow, one_pow], ?_⟩
  intro _ n a ha
  have h : (a - 1) ^ (p ^ n) = 0 := by rw [sub_pow_char_pow, one_pow, ha, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero) |>.1 h)
