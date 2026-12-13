import OMAStatements.S_mo_407854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  have hs : Function.Surjective (Abelianization.of : G →* Abelianization G) := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨a, rfl⟩
  refine ⟨hs, Abelianization.ker_of G, fun A _ => ?_⟩
  refine ⟨fun F₁ F₂ h => ?_, fun f => ⟨Abelianization.lift f, ?_⟩⟩
  · ext x
    exact DFunLike.congr_fun h x
  · ext x
    simp
