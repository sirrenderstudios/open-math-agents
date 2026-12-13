import OMAStatements.S_mo_401958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401958.main := by
  intro A _ hult
  have hnat : ∀ m : ℕ, ‖(m : A)‖ ≤ ‖(1 : A)‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (hult _ _).trans (max_le ih le_rfl)
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → A) (B : ℝ), 0 ≤ B → (∀ i ∈ s, ‖f i‖ ≤ B) →
      ‖∑ i ∈ s, f i‖ ≤ B := by
    intro s f B hB
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hB
    | insert a s ha ih =>
      intro h
      rw [Finset.sum_insert ha]
      exact (hult _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
  refine ⟨{ carrier := {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}, mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, fun n => ?_⟩
    rw [mul_pow]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC 0)))
  · exact ⟨‖(1 : A)‖, fun n => by rw [one_pow]⟩
  · rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    refine ⟨C * D * ‖(1 : A)‖, fun n => ?_⟩
    rw [add_pow]
    refine hsum _ _ _ (mul_nonneg (mul_nonneg hC0 hD0) (norm_nonneg _)) (fun i _ => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (hC i) (hD _) (norm_nonneg _) hC0))
      (hnat _) (norm_nonneg _) (mul_nonneg hC0 hD0))
  · refine ⟨‖(1 : A)‖, fun n => ?_⟩
    rcases n with _ | n
    · simp
    · simp [pow_succ]
  · rintro x ⟨C, hC⟩
    refine ⟨C, fun n => ?_⟩
    rcases n.even_or_odd with h | h
    · rw [h.neg_pow]; exact hC n
    · rw [h.neg_pow, norm_neg]; exact hC n
