-- Upstream: statements/mo-23299.lean (declaration OMA.S_mo_23299.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_23299
import Mathlib

open scoped BigOperators
open OMA.S_mo_23299

theorem OMA.solution : type_of% @OMA.S_mo_23299.main := by
  refine ⟨?_, ?_⟩
  · intro n k u q hq _
    calc |∑ i ∈ Finset.univ.filter (fun i => |u i| ≤ q), u i ^ k|
        ≤ ∑ i ∈ Finset.univ.filter (fun i => |u i| ≤ q), |u i ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => |u i| ≤ q), q ^ k := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hi).2 k
      _ ≤ ∑ _i : Fin n, q ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg hq k)
      _ = n * q ^ k := by simp
  · intro ι Ω _ _ A B flip L hA hB hL
    have hfl : (fun x => ∏ i, B i x) = fun x => (fun y => ∏ i, A i y) (flip x) := by
      funext x
      simp [hA]
    have key : (fun x => ∑ p : ι → Fin 2,
          if Even (∑ i, (p i).val) then edgeProduct A B p x else 0)
        = (2 ^ Fintype.card ι / 2 : ℝ) • ((fun x => ∏ i, A i x) + fun x => ∏ i, B i x) := by
      funext x
      have e1 : ∑ p : ι → Fin 2, edgeProduct A B p x = ∏ i, (2 * A i x) := by
        simp only [edgeProduct]
        calc _ = ∏ i, ∑ j : Fin 2, (A i x + (-1 : ℝ) ^ (j : ℕ) * B i x) :=
              (Fintype.prod_sum _).symm
          _ = _ := by
              congr 1
              funext i
              simp [Fin.sum_univ_two]
              ring
      have e2 : ∑ p : ι → Fin 2, (-1 : ℝ) ^ (∑ i, (p i).val) * edgeProduct A B p x
          = ∏ i, (2 * B i x) := by
        simp only [edgeProduct, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        calc _ = ∏ i, ∑ j : Fin 2,
              ((-1 : ℝ) ^ (j : ℕ) * (A i x + (-1 : ℝ) ^ (j : ℕ) * B i x)) :=
              (Fintype.prod_sum _).symm
          _ = _ := by
              congr 1
              funext i
              simp [Fin.sum_univ_two]
              ring
      have e3 : ∀ p : ι → Fin 2, (if Even (∑ i, (p i).val) then edgeProduct A B p x else 0)
          = (edgeProduct A B p x + (-1 : ℝ) ^ (∑ i, (p i).val) * edgeProduct A B p x) / 2 := by
        intro p
        rcases Nat.even_or_odd (∑ i, (p i).val) with h | h
        · rw [if_pos h, h.neg_one_pow]
          ring
        · rw [if_neg (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]
          ring
      rw [Finset.sum_congr rfl (fun p _ => e3 p), ← Finset.sum_div, Finset.sum_add_distrib, e1, e2]
      simp [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    have lhs : (∑ p : ι → Fin 2, if Even (∑ i, (p i).val) then L (edgeProduct A B p) else 0)
        = L (fun x => ∑ p : ι → Fin 2,
            if Even (∑ i, (p i).val) then edgeProduct A B p x else 0) := by
      have h0 : (fun x => ∑ p : ι → Fin 2,
            if Even (∑ i, (p i).val) then edgeProduct A B p x else 0)
          = ∑ p : ι → Fin 2, if Even (∑ i, (p i).val) then edgeProduct A B p else 0 := by
        funext x
        rw [Finset.sum_apply]
        congr 1
        funext p
        split_ifs <;> rfl
      rw [h0, map_sum]
      congr 1
      funext p
      split_ifs <;> simp
    rw [lhs, key, map_smul, map_add, hfl,
      show (L fun x => (fun y => ∏ i, A i y) (flip x)) = L (fun y => ∏ i, A i y) from hL (fun y => ∏ i, A i y),
      smul_eq_mul]
    ring
