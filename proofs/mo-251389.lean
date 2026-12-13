import OMAStatements.S_mo_251389
import Mathlib

open OMA.S_mo_251389

theorem OMA.solution : type_of% @OMA.S_mo_251389.main := by
  intro n p q hp hq hps hqs
  have hdef : klDiv p q = ∑ i : Fin n, p i * Real.log (p i / q i) := rfl
  have e : ∀ i, p i * (q i / p i - 1) = q i - p i := fun i => by
    have := (hp i).ne'
    field_simp
  have hterm : ∀ i, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at h1
    rw [Real.log_div (hp i).ne' (hq i).ne']
    have h2 := mul_le_mul_of_nonneg_left h1 (hp i).le
    rw [e i] at h2
    nlinarith
  have hsum : ∑ i : Fin n, (p i * Real.log (p i / q i) - (p i - q i)) = klDiv p q := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hps, hqs, hdef]
    ring
  refine ⟨by rw [← hsum]; exact Finset.sum_nonneg fun i _ => hterm i, fun h => ?_, fun h => ?_⟩
  · rw [← hsum] at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h
    funext i
    by_contra hne
    have hi := h0 i (Finset.mem_univ i)
    have hne' : q i / p i ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq (hp i).ne').1 h1).symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos (hq i) (hp i)) hne'
    rw [Real.log_div (hq i).ne' (hp i).ne'] at h1
    rw [Real.log_div (hp i).ne' (hq i).ne'] at hi
    have h2 := mul_lt_mul_of_pos_left h1 (hp i)
    rw [e i] at h2
    nlinarith
  · rw [hdef, h]
    exact Finset.sum_eq_zero fun i _ => by rw [div_self (hq i).ne', Real.log_one, mul_zero]
