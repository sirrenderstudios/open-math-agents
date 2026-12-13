-- Upstream: statements/mo-369026.lean (declaration OMA.S_mo_369026.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_369026
import Mathlib

open OMA.S_mo_369026

theorem OMA369026.lt_iff {L : Type} [LinearOrder L] (a b : L) (z y : ℤ) :
    toLex (a, z) < toLex (b, y) ↔ a < b ∨ (a = b ∧ z < y) := by
  rw [Prod.Lex.lt_iff]
  simp only [ofLex_toLex]

theorem OMA369026.le_iff {L : Type} [LinearOrder L] (a b : L) (z y : ℤ) :
    toLex (a, z) ≤ toLex (b, y) ↔ a < b ∨ (a = b ∧ z ≤ y) := by
  rw [Prod.Lex.le_iff]
  simp only [ofLex_toLex]

theorem OMA369026.inf {L : Type} [LinearOrder L] (a b : L) (hab : a < b) (z y : ℤ) :
    ¬ (Set.Icc (toLex (a, z)) (toLex (b, y))).Finite := by
  intro hf
  refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (toLex (a, z + (n : ℤ)) : L ×ₗ ℤ)) ?_ ?_) hf
  · intro n m h
    have h2 := congrArg (fun x : L ×ₗ ℤ => (ofLex x).2) h
    simp at h2
    omega
  · intro n
    refine ⟨?_, ?_⟩
    · rw [OMA369026.le_iff]; right; exact ⟨rfl, by omega⟩
    · rw [OMA369026.le_iff]; left; exact hab

theorem OMA369026.fin {L : Type} [LinearOrder L] (a : L) (z y : ℤ) (h : z ≤ y) :
    (Set.Icc (toLex (a, z)) (toLex (a, y))).Finite := by
  refine ((Set.finite_Icc z y).image (fun t : ℤ => (toLex (a, t) : L ×ₗ ℤ))).subset ?_
  rintro w ⟨h1, h2⟩
  obtain ⟨⟨c, t⟩, rfl⟩ : ∃ p : L × ℤ, w = toLex p := ⟨ofLex w, rfl⟩
  rw [OMA369026.le_iff] at h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact absurd (h1.trans h2) (lt_irrefl _)
  · exact absurd (h2 ▸ h1) (lt_irrefl _)
  · exact absurd (h1 ▸ h2) (lt_irrefl _)
  · subst h1
    exact ⟨t, ⟨h1', h2'⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L _
  constructor
  · intro u
    obtain ⟨⟨a, z⟩, rfl⟩ : ∃ p : L × ℤ, u = toLex p := ⟨ofLex u, rfl⟩
    constructor
    · refine ⟨toLex (a, z + 1), ?_, ?_⟩
      · rw [OMA369026.lt_iff]; right; exact ⟨rfl, by omega⟩
      · intro w hw
        obtain ⟨⟨b, y⟩, rfl⟩ : ∃ p : L × ℤ, w = toLex p := ⟨ofLex w, rfl⟩
        rw [OMA369026.lt_iff] at hw
        rw [OMA369026.le_iff]
        rcases hw with hw | ⟨hw, hw'⟩
        · left; exact hw
        · right; exact ⟨hw, by omega⟩
    · refine ⟨toLex (a, z - 1), ?_, ?_⟩
      · rw [OMA369026.lt_iff]; right; exact ⟨rfl, by omega⟩
      · intro w hw
        obtain ⟨⟨b, y⟩, rfl⟩ : ∃ p : L × ℤ, w = toLex p := ⟨ofLex w, rfl⟩
        rw [OMA369026.lt_iff] at hw
        rw [OMA369026.le_iff]
        rcases hw with hw | ⟨hw, hw'⟩
        · left; exact hw
        · right; exact ⟨hw, by omega⟩
  · intro u v
    obtain ⟨⟨a, z⟩, rfl⟩ : ∃ p : L × ℤ, u = toLex p := ⟨ofLex u, rfl⟩
    obtain ⟨⟨b, y⟩, rfl⟩ : ∃ p : L × ℤ, v = toLex p := ⟨ofLex v, rfl⟩
    show (Set.Icc (min (toLex (a, z)) (toLex (b, y))) (max (toLex (a, z)) (toLex (b, y)))).Finite ↔ a = b
    rcases lt_trichotomy a b with hab | hab | hab
    · have huv : (toLex (a, z) : L ×ₗ ℤ) ≤ toLex (b, y) := by
        rw [OMA369026.le_iff]; left; exact hab
      rw [min_eq_left huv, max_eq_right huv]
      exact ⟨fun hf => absurd hf (OMA369026.inf a b hab z y), fun h => absurd h (ne_of_lt hab)⟩
    · subst hab
      refine ⟨fun _ => rfl, fun _ => ?_⟩
      rcases le_total z y with h | h
      · have huv : (toLex (a, z) : L ×ₗ ℤ) ≤ toLex (a, y) := by
          rw [OMA369026.le_iff]; right; exact ⟨rfl, h⟩
        rw [min_eq_left huv, max_eq_right huv]
        exact OMA369026.fin a z y h
      · have huv : (toLex (a, y) : L ×ₗ ℤ) ≤ toLex (a, z) := by
          rw [OMA369026.le_iff]; right; exact ⟨rfl, h⟩
        rw [min_eq_right huv, max_eq_left huv]
        exact OMA369026.fin a y z h
    · have huv : (toLex (b, y) : L ×ₗ ℤ) ≤ toLex (a, z) := by
        rw [OMA369026.le_iff]; left; exact hab
      rw [min_eq_right huv, max_eq_left huv]
      exact ⟨fun hf => absurd hf (OMA369026.inf b a hab y z), fun h => absurd h.symm (ne_of_lt hab)⟩
