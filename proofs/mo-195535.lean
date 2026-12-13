import OMAStatements.S_mo_195535
import Mathlib

open OMA.S_mo_195535

theorem OMA.solution : type_of% @OMA.S_mo_195535.main := by
  have hstep : ∀ k : ℕ, blockEdge (k + 1) = blockEdge k - 1 / (2 * ((k : ℝ) + 1)) := fun k => rfl
  have h2 : ∀ n : ℕ,
      -blockEdge n = (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp [blockEdge]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, hstep]
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨fun k => ?_, h2, fun M => ?_⟩
  · have hsum : ∑ j ∈ Finset.range (k + 1), (blockEdge j - 1 / 2) =
        blockEdge (k + 1) * ((k : ℝ) + 1) := by
      induction k with
      | zero => simp [hstep, blockEdge]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, hstep (k + 1)]
        have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h3 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    rw [hsum]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · obtain ⟨n, hn⟩ :=
      (Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop (2 * M + 1)).exists
    refine ⟨n, ?_⟩
    rw [h2 n]
    linarith
