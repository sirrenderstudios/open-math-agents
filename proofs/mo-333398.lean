import OMAStatements.S_mo_333398
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_333398.main := by
  exact nerveAdjunction.rightAdjoint_preservesLimits
