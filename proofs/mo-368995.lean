-- Upstream: statements/mo-368995.lean (declaration OMA.S_mo_368995.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_368995
import Mathlib

namespace OMA.S_mo_368995

theorem sb_cast (a b : ℕ) :
    ((b : ℚ) - a) * ((a + b - 1 : ℕ) : ℚ) = ((b : ℚ) - a) * ((a : ℚ) + b - 1) := by
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  · rw [Nat.cast_sub h]
    push_cast
    ring

def sbg (i j k : ℕ) : ℚ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

theorem sbg_zero (x y z : ℕ) (h : 3 ≤ x ∨ 3 ≤ y ∨ 3 ≤ z) : sbg x y z = 0 := by
  unfold sbg
  split <;> first | rfl | (exfalso; omega)

set_option maxHeartbeats 1000000 in
theorem sbg_anti (i j k : ℕ) : sbg j i k = -sbg i j k ∧ sbg i k j = -sbg i j k := by
  by_cases hb : i ≤ 2 ∧ j ≤ 2 ∧ k ≤ 2
  · obtain ⟨hi, hj, hk⟩ := hb
    interval_cases i <;> interval_cases j <;> interval_cases k <;> simp [sbg]
  · rw [sbg_zero i j k (by omega), sbg_zero j i k (by omega), sbg_zero i k j (by omega)]
    norm_num

set_option maxHeartbeats 8000000 in
theorem sbg_cocycle (i j k l : ℕ) :
    -(((j : ℚ) - (i : ℚ)) * sbg (i + j - 1) k l) +
       (((k : ℚ) - (i : ℚ)) * sbg (i + k - 1) j l) -
       (((l : ℚ) - (i : ℚ)) * sbg (i + l - 1) j k) -
       (((k : ℚ) - (j : ℚ)) * sbg (j + k - 1) i l) +
       (((l : ℚ) - (j : ℚ)) * sbg (j + l - 1) i k) -
       (((l : ℚ) - (k : ℚ)) * sbg (k + l - 1) i j) = 0 := by
  by_cases hb : i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ l ≤ 3
  · obtain ⟨hi, hj, hk, hl⟩ := hb
    interval_cases i <;> interval_cases j <;> interval_cases k <;> interval_cases l <;>
      simp [sbg] <;> norm_num
  · rw [sbg_zero (i + j - 1) k l (by omega), sbg_zero (i + k - 1) j l (by omega),
      sbg_zero (i + l - 1) j k (by omega), sbg_zero (j + k - 1) i l (by omega),
      sbg_zero (j + l - 1) i k (by omega), sbg_zero (k + l - 1) i j (by omega)]
    ring

theorem sb_main : type_of% @main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b c
    have h1 := sb_cast a b
    have h2 := sb_cast b c
    have h3 := sb_cast c a
    linear_combination (-1 : ℚ) * h1 - h2 - h3
  · intro ω h n
    have := h 0 (n + 1)
    simp only [zero_add, Nat.add_sub_cancel] at this
    push_cast at this
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
    · exact h0
  · intro ωX ωY hX hY _ a b
    have h1 := hX 0 b (a + 1) 0
    have h2 := hY a 0 0 (b + 1)
    simp only [zero_add, add_zero, Nat.add_sub_cancel] at h1 h2
    push_cast at h1 h2
    constructor
    · rcases mul_eq_zero.mp h1 with h0 | h0
      · linarith [(a.cast_nonneg : (0 : ℚ) ≤ a)]
      · exact h0
    · rcases mul_eq_zero.mp h2 with h0 | h0
      · linarith [(b.cast_nonneg : (0 : ℚ) ≤ b)]
      · exact h0
  · intro ω hω hc
    refine ⟨fun s => if s = 1 then ω 0 2 / 2 else ω s 1 / (1 - s), fun m n => ?_⟩
    by_cases h0 : m + n = 0
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      have := hω 0 0
      simp
      linarith
    by_cases h2 : m + n = 2
    · have e : m + n - 1 = 1 := by omega
      simp only [e, if_true]
      have : m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1 ∨ m = 2 ∧ n = 0 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · push_cast
        ring
      · have := hω 1 1
        norm_num
        linarith
      · have := hω 2 0
        norm_num
        linarith
    · have e : m + n - 1 ≠ 1 := by omega
      simp only [e, if_false]
      have h := hc 1 m n
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
      rw [hω n m] at h
      push_cast at h
      have hs : ((m + n - 1 : ℕ) : ℚ) = (m : ℚ) + n - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hs]
      have hne : (1 : ℚ) - ((m : ℚ) + n - 1) ≠ 0 := by
        intro h'
        apply h2
        have : (m : ℚ) + n = 2 := by linarith
        exact_mod_cast this
      rw [mul_div_assoc', eq_div_iff hne]
      linear_combination -h
  · intro gv
    have hg : gv = sbg := by
      funext i j k
      rfl
    rw [hg]
    exact ⟨sbg_anti, sbg_cocycle, fun β hβ h => by
      have h11 := hβ 1 1
      have h20 := hβ 2 0
      norm_num [sbg] at h
      linarith⟩
  · intro q w hw hs i
    have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
    have h2 : ∑ j ∈ Finset.univ.erase i, (-1 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, w j :=
      Finset.sum_le_sum (fun j _ => hw j)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have hq : 1 ≤ q := i.pos
    rw [Nat.cast_sub hq] at h2
    push_cast at h2
    linarith

end OMA.S_mo_368995

theorem OMA.solution : type_of% @OMA.S_mo_368995.main := OMA.S_mo_368995.sb_main
