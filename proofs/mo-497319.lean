import OMAStatements.S_mo_497319
import Mathlib

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  rcases lt_or_ge a ℵ₀ with h | h
  · obtain ⟨n, rfl⟩ := lt_aleph0.1 h
    have hn : ¬ ℵ₀ ≤ (n : Cardinal) := not_le.mpr h
    simp only [hn, or_false]
    norm_cast
    refine ⟨by omega, ?_⟩
    constructor
    · intro e
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · interval_cases n <;> simp_all
      · exfalso
        have := Nat.pow_lt_pow_left (show 2 < n by omega) (show n ≠ 0 by omega)
        omega
    · rintro (rfl | rfl) <;> rfl
  · simp [h, add_eq_self h, power_self_eq h]
