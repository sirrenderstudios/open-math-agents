import OMAStatements.S_mo_265791
import Mathlib

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_265791.main := by
  constructor
  · intro K L _ _ _ _ x
    exact ⟨K⟮x⟯, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
      IntermediateField.mem_adjoin_simple_self K x⟩
  · intro K L _ _ _ _ x
    haveI : FiniteDimensional K K⟮x⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    haveI : Algebra.IsSeparable K (IntermediateField.normalClosure K K⟮x⟯ L) :=
      Algebra.IsSeparable.of_algHom K L (IntermediateField.normalClosure K K⟮x⟯ L).val
    refine ⟨IntermediateField.normalClosure K K⟮x⟯ L, inferInstance, ⟨⟩, ?_⟩
    exact IntermediateField.le_normalClosure K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x)
