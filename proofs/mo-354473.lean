import OMAStatements.S_mo_354473
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_354473.main := by
  refine ⟨fun G H _ _ => ⟨(SingleObj.mapHom G H).symm⟩, fun P Q _ _ =>
    ⟨⟨fun F => ⟨F.obj, F.monotone⟩, fun f => f.monotone.functor, fun F => ?_, fun f => rfl⟩⟩⟩
  exact CategoryTheory.Functor.ext (fun X => rfl) (fun _ _ _ => Subsingleton.elim _ _)
