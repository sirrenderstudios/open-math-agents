-- Upstream: statements/mo-328103.lean (declaration OMA.S_mo_328103.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_328103
import Mathlib

open OMA.S_mo_328103

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a ha
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ‖a ^ n‖ := fun n hn => norm_pos_iff.mpr (ha n hn)
  refine ⟨fun m n hm hn => ?_, fun n hn => ?_⟩
  · rw [← Real.log_mul (hpos m hm).ne' (hpos n hn).ne']
    refine Real.log_le_log (hpos (m + n) (by omega)) ?_
    rw [pow_add]; exact norm_mul_le _ _
  · rw [← Real.log_pow]
    have h1 : (‖a‖) ^ n ≥ ‖a ^ n‖ := norm_pow_le' a hn
    exact Real.log_le_log (hpos n hn) h1
