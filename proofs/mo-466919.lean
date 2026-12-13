import OMAStatements.S_mo_466919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  intro p q hp hq hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  refine ⟨?_, ?_, ?_⟩
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, -⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 hd
      rcases (Nat.dvd_prime hp).1 ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).1 hb with rfl | rfl <;> simp
    · have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
      rintro (h | h | h | h) <;> subst h <;> simp [hp.ne_zero, hq.ne_zero]
  · rw [hcop.card_divisors_mul, hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne,
      Finset.card_pair hq.one_lt.ne]
  · rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
