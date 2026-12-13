-- Upstream: statements/mo-339396.lean (declaration OMA.S_mo_339396.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_339396
import Mathlib

open OMA.S_mo_339396

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T hsym hpos
  have hco : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := by
    intro x
    have h1 : ‖T x + x‖ ^ 2 = ‖T x‖ ^ 2 + 2 * (inner ℂ (T x) x).re + ‖x‖ ^ 2 := norm_add_sq (𝕜 := ℂ) _ _
    have h2 : inner ℂ (T x) x = inner ℂ x (T x) := hsym x x
    have h3 := hpos x
    rw [← h2] at h3
    have : ‖x‖ ^ 2 ≤ ‖T x + x‖ ^ 2 := by nlinarith [sq_nonneg ‖T x‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  refine ⟨hco, fun x y h => ?_⟩
  have h0 : T (x - y) + (x - y) = 0 := by
    simp only [map_sub] at *
    have : T x + x = T y + y := h
    rw [sub_add_sub_comm, this, sub_self]
  have := hco (x - y)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
