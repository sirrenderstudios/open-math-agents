import OMAStatements.S_mo_310752
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  intro C _ J _ _ T _
  have h : HasColimitsOfShape J (Monad.Algebra T) :=
    ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩
  exact ⟨h, inferInstance⟩
