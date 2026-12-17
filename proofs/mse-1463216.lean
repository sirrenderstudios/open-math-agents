-- Upstream: statements/mse-1463216.lean (declaration OMA.S_mse_1463216.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mse_1463216
import Mathlib

open OMA.S_mse_1463216

theorem OMA.solution : type_of% @OMA.S_mse_1463216.main := by
  intro D r b
  rcases r with _ | r <;> rcases b with _ | b
  · rw [value]; simp
  · rw [value]; push_cast; exact le_max_left _ _
  · rw [value]; push_cast; exact le_max_left _ _
  · rw [value]; push_cast; exact le_max_left _ _
