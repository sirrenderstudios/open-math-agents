-- Upstream: statements/mo-366566.lean (declaration OMA.S_mo_366566.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_366566
import Mathlib

open OMA.S_mo_366566

theorem OMA.solution : type_of% @OMA.S_mo_366566.main := by
  intro M zero succ lt h0 hs N P hz hsucc
  have hnum : ∀ k, P (numeral zero succ k) := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih => exact hsucc _ ih
  induction N with
  | zero =>
    intro x hx
    exact absurd hx (h0 x)
  | succ N ih =>
    intro x hx
    rcases (hs x _).mp hx with h | h
    · exact ih x h
    · rw [h]
      exact hnum N
