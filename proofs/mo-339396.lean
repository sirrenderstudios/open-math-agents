-- Upstream: statements/mo-339396.lean (declaration OMA.S_mo_339396.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_339396
import Mathlib

open OMA.S_mo_339396

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T _ hp
  have key : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := by
    intro x
    by_cases hx : ‖x‖ = 0
    · rw [hx]
      exact norm_nonneg _
    have h1 : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖T x + x‖ := by
      calc ‖x‖ * ‖x‖ = (inner ℂ x x).re := (inner_self_eq_norm_mul_norm (𝕜 := ℂ) x).symm
        _ ≤ (inner ℂ x (T x + x)).re := by
          rw [inner_add_right, Complex.add_re]
          linarith [hp x]
        _ ≤ ‖inner ℂ x (T x + x)‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖T x + x‖ := norm_inner_le_norm _ _
    have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    exact le_of_mul_le_mul_left h1 hpos
  refine ⟨key, ?_⟩
  intro x y hxy
  have hxy' : T x + x = T y + y := hxy
  have h0 : T (x - y) + (x - y) = 0 := by
    rw [map_sub, sub_add_sub_comm, hxy', sub_self]
  have h := key (x - y)
  rw [h0, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
