-- Upstream: statements/mo-405171.lean (declaration OMA.S_mo_405171.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_405171
import Mathlib

open OMA.S_mo_405171

theorem OMA.solution : type_of% @OMA.S_mo_405171.main := by
  intro F _ _
  classical
  refine ⟨fun d hd => ?_, fun p _ _ => ?_⟩
  · rw [← Finite.injective_iff_surjective]
    constructor
    · intro hinj
      by_contra hc
      obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hc
      haveI := Fact.mk hl
      have hcard : l ∣ Fintype.card Fˣ := by
        rw [Fintype.card_units]; exact hld.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card l hcard
      have hud : u ^ d = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [hu]; exact hld.trans (Nat.gcd_dvd_left _ _))
      have h1 : (u : F) ^ d = 1 ^ d := by
        rw [one_pow, ← Units.val_pow_eq_pow_val, hud, Units.val_one]
      have hu1 : u = 1 := Units.ext (hinj h1)
      rw [hu1, orderOf_one] at hu
      exact hl.one_lt.ne hu
    · intro hcop x y hxy
      simp only at hxy
      have hd0 : d ≠ 0 := by omega
      by_cases hy : y = 0
      · subst hy
        rw [zero_pow hd0] at hxy
        exact (pow_eq_zero_iff hd0).1 hxy
      · have hx : x ≠ 0 := by
          rintro rfl
          rw [zero_pow hd0] at hxy
          exact hy ((pow_eq_zero_iff hd0).1 hxy.symm)
        have hz : (x / y) ^ d = 1 := by rw [div_pow, hxy, div_self (pow_ne_zero _ hy)]
        have hz2 := FiniteField.pow_card_sub_one_eq_one (x / y) (div_ne_zero hx hy)
        have := pow_gcd_eq_one.2 ⟨hz, hz2⟩
        rwa [Nat.Coprime.gcd_eq_one hcop, pow_one, div_eq_one_iff_eq hy] at this
  · have hinj : Function.Injective (fun x : F => x ^ p) := frobenius_inj F p
    exact ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
