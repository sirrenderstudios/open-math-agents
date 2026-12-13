import OMAStatements.S_mo_218146
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_218146.main := by
  intro C _ _
  exact ⟨Mon.equivLaxMonoidalFunctorPUnit⟩
