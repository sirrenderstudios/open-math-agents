-- Upstream: statements/mo-408188.lean (declaration OMA.S_mo_408188.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_408188
import Mathlib

open OMA.S_mo_408188

namespace OMA.S_mo_408188.Aux

theorem part1 (r1 r2 n : ℕ) :
    ((r1 + 2 * r2 : ℕ) : ℤ) - (archInvDim r1 r2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  unfold archInvDim borelRank
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h]; ring
  · simp [h]; ring

theorem part2 (r1 r2 : ℕ) (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    ((S.kRank (2 * n - 1) : ℤ) - (S.kRank (2 * n - 2) : ℤ) = (borelRank r1 r2 n : ℤ)) ∧
      (borelRank r1 r2 n ≤ S.kRank (2 * n - 1)) ∧
      ((S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n) ↔ S.hEt 2 n = 0) := by
  have h1 := S.ql_odd n hn
  have h2 := S.ql_even n hn
  have h0 := S.h0_vanish n hn
  have ht := S.tate_euler n hn
  have hp := part1 r1 r2 n
  rw [h0] at ht
  rw [h1, h2]
  refine ⟨by push_cast at ht hp ⊢; linarith, by push_cast at ht hp; omega, ?_⟩
  constructor
  · rintro ⟨a, _⟩; exact a
  · intro a; refine ⟨a, ?_⟩; omega

theorem coinv_iff {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    CoinvTrivial f a ↔ f.eval a ≠ 0 := by
  have : CoinvTrivial f a ↔ IsCoprime f (Polynomial.X - Polynomial.C a) := Iff.rfl
  rw [this, isCoprime_comm, (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd,
    Polynomial.dvd_iff_isRoot]
  rfl

end OMA.S_mo_408188.Aux

open OMA.S_mo_408188.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_408188.main := by
  have P4 : ∀ (r1 r2 : ℕ) (δ : ℕ → ℕ),
      ∃ S : QLTateSystem r1 r2,
        ∀ n : ℕ, 2 ≤ n →
          S.hEt 2 n = δ n ∧
          S.kRank (2 * n - 2) = δ n ∧
          S.kRank (2 * n - 1) = borelRank r1 r2 n + δ n := by
    intro r1 r2 δ
    refine ⟨{ kRank := fun j => if j % 2 = 0 then δ (j / 2 + 1)
                else borelRank r1 r2 ((j + 1) / 2) + δ ((j + 1) / 2)
              hEt := fun i n => if i = 1 then borelRank r1 r2 n + δ n
                else if i = 2 then δ n else 0
              ql_odd := ?_, ql_even := ?_, h0_vanish := ?_, tate_euler := ?_ }, ?_⟩
    · intro n hn
      simp [show (2 * n - 1) % 2 = 1 by omega, show (2 * n - 1 + 1) / 2 = n by omega]
    · intro n hn
      simp [show (2 * n - 2) % 2 = 0 by omega, show (2 * n - 2) / 2 + 1 = n by omega]
    · intro n _; simp
    · intro n _
      simp only [show (2 : ℕ) ≠ 1 by norm_num, show (0 : ℕ) ≠ 1 by norm_num,
        show (0 : ℕ) ≠ 2 by norm_num, if_false]
      have := part1 r1 r2 n
      push_cast at this ⊢
      linarith
    · intro n hn
      simp only [show (2 : ℕ) ≠ 1 by norm_num, if_false, if_true]
      refine ⟨trivial, ?_, ?_⟩
      · rw [if_pos (by omega), show (2 * n - 2) / 2 + 1 = n by omega]
      · rw [if_neg (by omega), show (2 * n - 1 + 1) / 2 = n by omega]
  refine ⟨part1, part2, ?_, P4, ?_, fun K _ => coinv_iff, ?_⟩
  · intro S
    refine ⟨fun m hm => ?_, fun hz i hi => ?_⟩
    · have := (part2 1 0 S (2 * m + 1) (by omega)).2.1
      rw [show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega] at this
      refine le_trans ?_ this
      simp [borelRank, Nat.add_mod]
    · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have := (part2 1 0 S (j + 1) (by omega)).2.2.mpr (hz (j + 1) (by omega))
        rw [show 2 * (j + 1) - 2 = j + j by omega] at this
        rw [this.1, if_neg (by omega)]
      · have := (part2 1 0 S (j + 1) (by omega)).2.2.mpr (hz (j + 1) (by omega))
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at this
        rw [this.2]
        unfold borelRank
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
  · obtain ⟨S, hS⟩ := P4 1 0 (fun _ => 1)
    refine ⟨S, ?_, ?_⟩
    · exact (hS 2 le_rfl).2.1
    · have := (hS 2 le_rfl).2.2
      simpa [borelRank] using this
  · intro K _ r1 r2 f κ S hf hκ hS
    classical
    refine ⟨f.roots.toFinset.preimage κ (hκ.injOn), ?_, ?_⟩
    · rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
    · intro n hn hbad
      have hev : f.eval (κ n) ≠ 0 := by
        intro h0
        apply hbad
        rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hf]
        exact h0
      have h2 := hS n hn ((coinv_iff f (κ n)).mpr hev)
      exact (part2 r1 r2 S n hn).2.2.mpr h2
