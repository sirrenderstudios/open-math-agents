import OMAStatements.S_mo_441174
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  intro G A _ _
  refine ⟨fun F₁ F₂ h => ?_, fun f => ⟨Abelianization.lift f, ?_⟩⟩
  · ext x
    exact DFunLike.congr_fun h x
  · ext x
    simp
