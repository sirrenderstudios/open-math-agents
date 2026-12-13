import OMAStatements.S_mo_241665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  haveI : Module.Free ℤ M := inferInstance
  exact ⟨Module.finrank ℤ M, ⟨(Module.finBasis ℤ M).equivFun.toAddEquiv⟩⟩
