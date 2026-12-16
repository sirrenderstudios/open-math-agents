-- Upstream: statements/mo-324003.lean (declaration OMA.S_mo_324003.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_324003
import Mathlib

open OMA.S_mo_324003

namespace OMA.P_mo_324003

variable {G : Type} [Group G] [DecidableEq G]

theorem hasWord_zero (S : Finset G) (g : G) : HasWord S 0 g ↔ g = 1 := by
  constructor
  · rintro ⟨w, hl, -, hp⟩
    cases w with
    | nil => simpa using hp.symm
    | cons a w => simp at hl
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

theorem mem_reached (S : Finset G) : ∀ n g, g ∈ reached S n ↔ ∃ m ≤ n, HasWord S m g := by
  intro n
  induction n with
  | zero =>
    intro g
    simp only [reached, Finset.mem_singleton, Nat.le_zero, exists_eq_left, hasWord_zero]
  | succ n ih =>
    intro g
    simp only [reached, extend, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro (h | ⟨s, hs, h, hh, rfl⟩)
      · obtain ⟨m, hm, hw⟩ := (ih g).1 h
        exact ⟨m, by omega, hw⟩
      · obtain ⟨m, hm, w, hl, hS, hp⟩ := (ih h).1 hh
        refine ⟨m + 1, by omega, s :: w, by simp [hl], ?_, by simp [hp]⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hs
        · exact hS x hx
    · rintro ⟨m, hm, w, hl, hS, hp⟩
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact Or.inl ((ih g).2 ⟨m, by omega, w, hl, hS, hp⟩)
      · have hmn : m = n + 1 := by omega
        subst hmn
        cases w with
        | nil => simp at hl
        | cons s w' =>
          right
          refine ⟨s, hS s (by simp), w'.prod,
            (ih _).2 ⟨n, le_rfl, w', by simpa using hl, fun x hx => hS x (by simp [hx]), rfl⟩, ?_⟩
          simpa using hp

theorem mono (S : Finset G) (n : ℕ) : reached S n ⊆ reached S (n + 1) :=
  Finset.subset_union_left

theorem stable (S : Finset G) (k : ℕ) (h : reached S (k + 1) = reached S k) :
    reached S (k + 1 + 1) = reached S (k + 1) := by
  show extend S (reached S (k + 1)) = reached S (k + 1)
  rw [h]
  exact h

theorem grow (S : Finset G) :
    ∀ k, reached S (k + 1) = reached S k ∨ k + 2 ≤ (reached S (k + 1)).card := by
  intro k
  induction k with
  | zero =>
    by_cases h : reached S (0 + 1) = reached S 0
    · exact Or.inl h
    · right
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mono S 0, Ne.symm h⟩)
      have h0 : (reached S 0).card = 1 := Finset.card_singleton _
      omega
  | succ k ih =>
    by_cases h : reached S (k + 1 + 1) = reached S (k + 1)
    · exact Or.inl h
    · right
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨mono S (k + 1), Ne.symm h⟩)
      rcases ih with h' | h'
      · exact absurd (stable S k h') h
      · omega

end OMA.P_mo_324003

open OMA.P_mo_324003 in
theorem OMA.solution : type_of% @OMA.S_mo_324003.main := by
  intro G _ _ _ S n
  refine ⟨?_, ?_⟩
  · cases n with
    | zero =>
      simp only [countNew, growth]
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reached]
      constructor
      · rintro ⟨m, hm, hw⟩
        obtain rfl : m = 0 := by omega
        exact ⟨hw, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rintro ⟨hw, -⟩
        exact ⟨0, le_rfl, hw⟩
    | succ n =>
      simp only [countNew, growth]
      congr 1
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_reached]
      constructor
      · rintro ⟨⟨m, hm, hw⟩, hn⟩
        have hm' : m = n + 1 := by
          by_contra hne
          exact hn ⟨m, by omega, hw⟩
        subst hm'
        exact ⟨hw, fun k hk hk' => hn ⟨k, by omega, hk'⟩⟩
      · rintro ⟨hw, hn⟩
        exact ⟨⟨n + 1, le_rfl, hw⟩, fun ⟨k, hk, hk'⟩ => hn k (by omega) hk'⟩
  · intro hcard
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    cases n with
    | zero => omega
    | succ k =>
      simp only [countNew]
      rcases grow S k with h | h
      · rw [h, Finset.sdiff_self, Finset.card_empty]
      · have := Finset.card_le_univ (reached S (k + 1))
        omega
