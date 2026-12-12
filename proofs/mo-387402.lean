-- Upstream: statements/mo-387402.lean (declaration OMA.S_mo_387402.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_387402
import Mathlib

open OMA.S_mo_387402
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387402.main := by
  intro E _ _ n df dg η
  constructor
  · intro h
    rcases h with h | h
    · have : ((n : ℝ) - 2) = 0 := by rw [h]; norm_num
      simp [this]
    · subst h; simp
  · intro hn h1 h2
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) ≠ 0 := by
      apply div_ne_zero <;> linarith
    have h3 : ⟪df, df - (dg + η)⟫_ℝ = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hc
      · exact h
    have h4 : ⟪df, df⟫_ℝ = ⟪df, dg⟫_ℝ := by
      rw [inner_sub_right, inner_add_right, h1] at h3
      linarith
    have hsq : ‖df‖ ^ 2 = ⟪df, dg⟫_ℝ := by rw [← h4, real_inner_self_eq_norm_sq]
    have hle : ‖df‖ ≤ ‖dg‖ := by
      have hh : ⟪df, dg⟫_ℝ ≤ ‖df‖ * ‖dg‖ := real_inner_le_norm df dg
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < ‖df‖ := lt_of_le_of_lt (norm_nonneg _) hlt
      nlinarith
    refine ⟨hsq, ?_, hle, ?_, ?_⟩
    · have : ‖df - (1 / 2 : ℝ) • dg‖ ^ 2 = ((1 / 2 : ℝ) * ‖dg‖) ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hsq]
        simp only [Real.norm_eq_abs]
        rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp this
    · constructor
      · intro h
        have : ‖df - dg‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, ← hsq, h]; ring
        have : ‖df - dg‖ = 0 := by simpa using this
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      · intro h; rw [h]
    · intro h
      subst h
      have : ‖df‖ = 0 := le_antisymm (by simpa using hle) (norm_nonneg _)
      exact norm_eq_zero.mp this
