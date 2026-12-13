import OMAStatements.S_mo_429024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429024.main := by
  intro H _ _ m X Xs hX L
  have hL : ∀ u v : H, inner ℝ (L u) v = ∑ i : Fin m, inner ℝ (X i u) (X i v) := by
    intro u v
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm, ← hX i v (X i u), real_inner_comm]
  refine ⟨fun u v => ?_, fun u => ?_, fun lam u hu h => ?_⟩
  · rw [hL u v, ← real_inner_comm u (L v), hL v u]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  · have h1 : inner ℝ (L u) u = ∑ i : Fin m, ‖X i u‖ ^ 2 := by
      rw [hL]
      exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
    exact ⟨h1, by rw [h1]; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  · have h1 : inner ℝ (L u) u = lam * ‖u‖ ^ 2 := by
      rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h2 : 0 ≤ inner ℝ (L u) u := by
      rw [hL]
      exact Finset.sum_nonneg fun i _ => real_inner_self_nonneg
    rw [h1] at h2
    have h3 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
