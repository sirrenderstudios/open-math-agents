import OMAStatements.S_mo_477384
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_477384.main := by
  intro P _
  refine ⟨fun x y => ⟨fun f g => Subsingleton.elim f g⟩, fun x₀ => ⟨?_, ?_⟩, fun x₁ => ⟨?_, ?_⟩⟩
  · rintro ⟨h⟩ y
    exact leOfHom (h.to y)
  · intro h
    exact ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h y)) (fun y m => Subsingleton.elim _ _)⟩
  · rintro ⟨h⟩ y
    exact leOfHom (h.from y)
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun y => homOfLE (h y)) (fun y m => Subsingleton.elim _ _)⟩
