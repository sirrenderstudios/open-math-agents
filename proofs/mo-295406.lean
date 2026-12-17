-- Upstream: statements/mo-295406.lean (declaration OMA.S_mo_295406.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_295406
import Mathlib

open OMA.S_mo_295406

namespace OMA.S_mo_295406.Aux

theorem hasse (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) :
    a ^ 2 < 4 * (p : ℤ) := by
  rcases lt_or_eq_of_le h with h | h
  · exact h
  exfalso
  have h2 : (2 : ℤ) ∣ a := by
    have : (2 : ℤ) ∣ a ^ 2 := ⟨2 * p, by rw [h]; ring⟩
    exact Int.Prime.dvd_pow' (by norm_num) this
  obtain ⟨b, rfl⟩ := h2
  have hb : b ^ 2 = (p : ℤ) := by nlinarith
  have hb' : b.natAbs ^ 2 = p := by
    have : ((b.natAbs ^ 2 : ℕ) : ℤ) = p := by push_cast; rw [sq_abs]; exact hb
    exact_mod_cast this
  have hd : b.natAbs ∣ p := ⟨b.natAbs, by rw [← hb']; ring⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · rw [h1] at hb'; norm_num at hb'; exact hp.one_lt.ne hb'
  · rw [h1] at hb'
    have := hp.two_le
    nlinarith

theorem indep {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) (hπ : π * π - (a : R) * π + (p : R) = 0) :
    ∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0 := by
  intro m n hmn
  have h' := hasse p a hp h
  have e : (n : R) * π = -(m : R) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hmn
  have hc : π * (n : R) = (n : R) * π := (Int.cast_comm n π).symm
  have c1 : (n : R) ^ 2 * (π * π) = ((n : R) * π) * ((n : R) * π) := by
    simp only [sq, mul_assoc]
    rw [← mul_assoc π (n : R) π, hc, mul_assoc]
  have c2 : (n : R) ^ 2 * ((a : R) * π) = (n : R) * (a : R) * ((n : R) * π) := by
    simp only [sq, mul_assoc]
    rw [← mul_assoc (a : R), ← mul_assoc (n : R) (a : R), ← Int.cast_mul, ← Int.cast_mul,
      mul_comm a n]
  have h0 : (n : R) ^ 2 * (π * π - (a : R) * π + (p : R)) = 0 := by rw [hπ, mul_zero]
  rw [mul_add, mul_sub, c1, c2, e] at h0
  have key : (((-m) * (-m) - n * a * (-m) + n ^ 2 * (p : ℤ) : ℤ) : R) = 0 := by
    push_cast
    exact h0
  have key2 : (-m) * (-m) - n * a * (-m) + n ^ 2 * (p : ℤ) = 0 := by exact_mod_cast key
  have key' : m ^ 2 + a * m * n + p * n ^ 2 = 0 := by linear_combination key2
  have hn : n = 0 := by
    by_contra hn
    have : 0 < n ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * m + a * n)]
  subst hn
  simp at key'
  exact ⟨key', rfl⟩

theorem norank {M : Type} [AddCommGroup M] (w : Fin 4 → M) (hw : ZLinearIndep4 w) :
    ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  choose v hv using fun i => hφ (w i)
  have hnot : ¬ LinearIndependent ℤ v := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  apply hi
  apply hw g _ i
  have := congrArg φ hg
  simp only [map_sum, map_zsmul, hv, map_zero] at this
  exact this

end OMA.S_mo_295406.Aux

open OMA.S_mo_295406.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_295406.main := by
  have P2 : ∀ {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R),
        Nat.Prime p → a ^ 2 ≤ 4 * (p : ℤ) →
        π * π - (a : R) * π + (p : R) = 0 →
        (∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0) ∧
        ZLinearIndep4 (nsFrobClasses π) := by
    intro R _ _ p a π hp h hπ
    refine ⟨indep p a π hp h hπ, ?_⟩
    intro c hc
    simp only [Fin.sum_univ_four, nsFrobClasses] at hc
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_zero, smul_eq_mul] at hc
    obtain ⟨h0, h1, h2⟩ := hc
    have h01 : c 0 = 0 := by simpa using h0
    have h11 : c 1 = 0 := by simpa using h1
    have h23 := indep p a π hp h hπ (c 2) (c 3) (by
      simpa [zsmul_eq_mul] using h2)
    intro i
    fin_cases i
    · exact h01
    · exact h11
    · exact h23.1
    · exact h23.2
  refine ⟨fun p a hp h => hasse p a hp h, P2, fun w hw => norank w hw, ?_, ?_, ?_⟩
  · intro R _ _ p a π hp h hπ
    exact norank _ (P2 p a π hp h hπ).2
  · refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      have : (-4096 : ℚ) = 11 * z := by rw [← hz]; ring
      have h' : (-4096 : ℤ) = 11 * z := by exact_mod_cast this
      omega
    · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro d mp mm rc rn h
    refine ⟨⟨mp + mm + 2 * rc - (mp + mm + 2 * rc) / 2, by omega⟩, fun ρ hρ heq => ?_⟩
    obtain ⟨k, hk⟩ := hρ
    omega
