-- Upstream: statements/mo-270154.lean (declaration OMA.S_mo_270154.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_270154
import Mathlib

open OMA.S_mo_270154

theorem OMA.solution : type_of% @OMA.S_mo_270154.main := by
  intro H _ _ D S a
  constructor
  · have e : (D + S) * a - a * (D + S) = (D * a - a * D) + (S * a - a * S) := by
      simp only [add_mul, mul_add]
      abel
    rw [e]
    calc ‖(D * a - a * D) + (S * a - a * S)‖ ≤ ‖D * a - a * D‖ + ‖S * a - a * S‖ := norm_add_le _ _
      _ ≤ ‖D * a - a * D‖ + (‖S * a‖ + ‖a * S‖) := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ ‖D * a - a * D‖ + (‖S‖ * ‖a‖ + ‖a‖ * ‖S‖) := by
        gcongr <;> exact norm_mul_le _ _
      _ = ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖ := by ring
  · intro hD hS t x y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hD, hS, Complex.conj_ofReal]
