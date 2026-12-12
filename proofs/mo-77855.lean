-- Upstream: statements/mo-77855.lean (declaration OMA.S_mo_77855.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_77855
import Mathlib

open OMA.S_mo_77855

namespace SB77855

lemma aux_ge (x : Nat) : ∀ (k : Nat) (r : (j : Nat) → j < k → Nat) (j : Nat) (hj : j < k),
    memHF j x = true → r j hj + 1 ≤ rankHFAux x k r := by
  intro k
  induction k with
  | zero => intro r j hj; omega
  | succ k ih =>
    intro r j hj hm
    simp only [rankHFAux]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have := ih (fun i hi => r i (Nat.lt_succ_of_lt hi)) j h hm
      split_ifs
      · exact le_trans this (Nat.le_max_left _ _)
      · exact this
    · subst h
      rw [if_pos hm]
      exact Nat.le_max_right _ _

lemma mono (y x : Nat) (h : memHF y x = true) : rankHF y < rankHF x := by
  have hyx : y < x := by
    have h1 : 2 ^ y ≤ x := Nat.ge_two_pow_of_testBit h
    have h2 : y < 2 ^ y := Nat.lt_two_pow_self
    omega
  have := aux_ge x x (fun j _ => rankHF j) y hyx h
  have e : rankHF x = rankHFAux x x (fun j _ => rankHF j) := by rw [rankHF]
  omega

lemma bound (r : Nat) : ∀ x : Nat, rankHF x ≤ r → x < rankBound r := by
  induction r with
  | zero =>
    intro x hx
    have : x < 2 ^ 0 := Nat.lt_pow_two_of_testBit x (fun i _ => by
      by_contra hc
      have := mono i x (by simpa [memHF] using hc)
      omega)
    simpa [rankBound] using this
  | succ r ih =>
    intro x hx
    simp only [rankBound]
    apply Nat.lt_pow_two_of_testBit x
    intro i hi
    by_contra hc
    have := mono i x (by simpa [memHF] using hc)
    have := ih i (by omega)
    omega

lemma mem_lt (b s : Nat) (h : memHF b s = true) : b < s := by
  have h1 : 2 ^ b ≤ s := Nat.ge_two_pow_of_testBit h
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

end SB77855

open SB77855 in
theorem OMA.solution : type_of% @OMA.S_mo_77855.main := by
  classical
  refine ⟨⟨mono, bound⟩, ?_, ?_, ?_, ?_⟩
  · intro s C f hC
    constructor
    · rintro ⟨N, hN⟩ b _
      exact ⟨N, fun a ha => hN a ha.1⟩
    · intro hF
      let g : Nat → Nat := fun b => if h : memHF b s = true then Classical.choose (hF b h) else 0
      refine ⟨∑ b ∈ Finset.range s, g b, fun a ha => ?_⟩
      have hm := hC a ha
      have h1 : a < g (f a) := by
        simp only [g, dif_pos hm]
        exact Classical.choose_spec (hF (f a) hm) a ⟨ha, rfl⟩
      have h2 : g (f a) ≤ ∑ b ∈ Finset.range s, g b :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (mem_lt _ _ hm))
      omega
  · refine ⟨fun _ A B f hs => ?_, fun _ => Classical.em⟩
    have key : ∀ b, B b → ∃ a, scottSub A f a ∧ f a = b := by
      intro b hb
      have ex : ∃ n, ∃ a, A a ∧ f a = b ∧ rankHF a = n := by
        obtain ⟨a, ha, hfa⟩ := hs b hb
        exact ⟨_, a, ha, hfa, rfl⟩
      obtain ⟨a, ha, hfa, hr⟩ := Nat.find_spec ex
      refine ⟨a, ⟨ha, fun a' ha' hf' => ?_⟩, hfa⟩
      rw [hr]
      exact Nat.find_min' ex ⟨a', ha', hf'.trans hfa, rfl⟩
    refine ⟨key, fun b hb => ?_⟩
    obtain ⟨a0, ⟨ha0, hmin⟩, hfa0⟩ := key b hb
    refine ⟨rankBound (rankHF a0), fun a ⟨⟨ha, hm⟩, hfa⟩ => bound _ _ ?_⟩
    exact hm a0 ha0 (hfa0.trans hfa.symm)
  · refine ⟨fun w a => a = 1 ∨ (w = true ∧ a = 0), fun _ b => b = 0, fun _ => 0, ?_, ?_, rfl, ?_⟩
    · rintro w w' a hle (h | ⟨rfl, rfl⟩)
      · exact Or.inl h
      · rcases hle with h | h
        · exact absurd h (by decide)
        · exact Or.inr ⟨h, rfl⟩
    · rintro w b rfl
      exact ⟨1, Or.inl rfl, rfl⟩
    · rintro a ⟨ha, hall⟩
      rcases ha with rfl | ⟨h, _⟩
      · have h1 := hall true (Or.inr rfl) 0 (Or.inr ⟨rfl, rfl⟩) rfl
        have h2 := mono 0 1 (by decide)
        omega
      · exact absurd h (by decide)
  · intro z h
    have := h (z - 1)
    omega
