-- Upstream: statements/mo-429437.lean (declaration OMA.S_mo_429437.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_429437
import Mathlib

open OMA.S_mo_429437

theorem OMA.solution : type_of% @OMA.S_mo_429437.main := by
  open CategoryTheory in
  (intro D _
   exact ⟨{
     toFun := fun F => ⟨F.obj (SingleObj.star _),
       F.map (IdemMon.idem : SingleObj.star IdemMon ⟶ SingleObj.star IdemMon),
       by rw [← F.map_comp]; rfl⟩
     invFun := fun p => {
       obj := fun _ => p.1
       map := fun {_ _} m => match m with
         | IdemMon.one => 𝟙 p.1
         | IdemMon.idem => p.2.1
       map_id := fun _ => rfl
       map_comp := by
         rintro _ _ _ (_|_) (_|_) <;>
           first | rfl | exact (Category.id_comp _).symm | exact (Category.comp_id _).symm | exact p.2.2.symm }
     left_inv := fun F => by
       fapply CategoryTheory.Functor.ext
       · intro X; rfl
       · rintro _ _ (_|_) <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;>
           first | rfl | exact (F.map_id _).symm
     right_inv := fun p => rfl }⟩)
