import OMAStatements.S_mo_146245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146245.main := by
  have part1 : ∀ (x : ℝ) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1 ∨ x = -1 := by
    intro x n hn h
    have h' : |x| ^ n = 1 := by rw [← abs_pow, h, abs_one]
    have h1 : |x| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg x) hn).1 h'
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨part1, ?_⟩
  intro V _ _ hV f n hn hf
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hV
  obtain ⟨c, hc⟩ := hspan (f v)
  have hpow : ∀ m : ℕ, (f ^ m) v = c ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, ← hc, smul_smul, pow_succ]
  have hcn : c ^ n = 1 := by
    have h1 := hpow n
    rw [hf] at h1
    have h1' : v = c ^ n • v := h1
    have h2 : (c ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1', sub_self]
    rcases smul_eq_zero.1 h2 with h | h
    · linarith
    · exact absurd h hv
  rcases part1 c n hn hcn with rfl | rfl
  · left
    intro w
    obtain ⟨d, rfl⟩ := hspan w
    rw [map_smul, ← hc, one_smul]
  · right
    intro w
    obtain ⟨d, rfl⟩ := hspan w
    rw [map_smul, ← hc]
    simp
