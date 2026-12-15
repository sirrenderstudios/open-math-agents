import OMAStatements.S_mo_96405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  intro L P Q hL hP hQ h0
  refine ⟨rfl, ?_⟩
  rw [show (fun ε => L ε + Q ε / P ε) = L + Q / P from rfl]
  rw [((hL.hasDerivAt).add ((hQ.hasDerivAt).div hP.hasDerivAt h0)).deriv]
  ring
