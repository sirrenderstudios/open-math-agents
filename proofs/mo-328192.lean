import OMAStatements.S_mo_328192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  exact ⟨⟨TopologicalSpace.NoetherianSpace.isCompact _⟩,
    fun S => TopologicalSpace.NoetherianSpace.isCompact S,
    fun U V _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
