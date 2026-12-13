import OMAStatements.S_mo_70319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  have part2 : ∀ (n : ℕ) [NeZero n] (c m : (ZMod n)ˣ) (e d : ℕ),
      e * d ≡ 1 [MOD Nat.totient n] → m ^ e = c → c ^ d = m := by
    intro n _ c m e d h hm
    rw [← hm, ← pow_mul]
    have h1 : m ^ (e * d) = m ^ 1 := by
      rw [pow_eq_pow_iff_modEq]
      exact h.of_dvd (orderOf_dvd_of_pow_eq_one (ZMod.pow_totient m))
    rw [h1, pow_one]
  refine ⟨fun G _ m₁ m₂ c => ⟨m₁ - c, m₂ - c, by abel, by abel⟩,
    fun n _ c m₁ m₂ e₁ d₁ e₂ d₂ h1 h2 hm1 hm2 =>
      ⟨part2 n c m₁ e₁ d₁ h1 hm1, part2 n c m₂ e₂ d₂ h2 hm2⟩, ?_⟩
  have ht : Nat.totient 77 = 60 := by
    have h77 : (77 : ℕ) = 7 * 11 := by norm_num
    rw [h77, Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  have h1 : 1 * 1 ≡ 1 [MOD Nat.totient 77] := Nat.ModEq.refl 1
  have h2 : 7 * 43 ≡ 1 [MOD Nat.totient 77] := by rw [ht]; decide
  have h2' : 43 * 7 ≡ 1 [MOD Nat.totient 77] := by rw [ht]; decide
  obtain ⟨c, hc⟩ : ∃ c : (ZMod 77)ˣ, (c : ZMod 77) = 2 :=
    ⟨ZMod.unitOfCoprime 2 (by norm_num), by simp⟩
  have hv : ((c ^ 43 : (ZMod 77)ˣ) : ZMod 77) ≠ ((c : (ZMod 77)ˣ) : ZMod 77) := by
    rw [Units.val_pow_eq_pow_val, hc]; decide
  refine ⟨c, c, c ^ 43, 1, 1, 7, 43, fun h => hv (by rw [← h]), h1, h2, pow_one c,
    part2 77 (c ^ 43) c 43 7 h2' rfl, pow_one c, rfl⟩
