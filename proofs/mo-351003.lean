import OMAStatements.S_mo_351003
import Mathlib

open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_351003.main := by
  intro C _ T
  exact ⟨⟨Monad.adj T⟩, (Monad.adj T).rightAdjoint_preservesLimits⟩
