-- Upstream: statements/mo-443214.lean (declaration OMA.S_mo_443214.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_443214
import Mathlib

open OMA.S_mo_443214

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν h0 h1 hm hu
  have hneg1 : ν (-1) = 1 := by
    have h : ν (-1) * ν (-1) = 1 := by
      rw [← hm]
      simp [h1]
    have h' : ((ν (-1) : NNReal) : ℝ) * ((ν (-1) : NNReal) : ℝ) = 1 := by exact_mod_cast h
    have hn : (0 : ℝ) ≤ ((ν (-1) : NNReal) : ℝ) := (ν (-1)).coe_nonneg
    have h2 : ((ν (-1) : NNReal) : ℝ) = 1 := by nlinarith
    exact_mod_cast h2
  have hneg : ∀ a, ν (-a) = ν a := fun a => by rw [← neg_one_mul, hm, hneg1, one_mul]
  have key : ∀ a b, ν a < ν b → ν (a + b) = max (ν a) (ν b) := by
    intro a b hab
    rw [max_eq_right hab.le]
    apply le_antisymm
    · exact (hu a b).trans (max_le hab.le le_rfl)
    · have h := hu (a + b) (-a)
      rw [add_neg_cancel_comm, hneg] at h
      rcases le_max_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' (not_le.mpr hab)
  refine ⟨fun a b => (hu a b).trans (max_le (le_add_of_nonneg_right zero_le') (le_add_of_nonneg_left zero_le')), hneg, fun a b hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h
  · rw [add_comm, max_comm]
    exact key b a h
