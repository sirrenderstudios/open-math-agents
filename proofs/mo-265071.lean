-- Upstream: statements/mo-265071.lean (declaration OMA.S_mo_265071.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_265071
import Mathlib

open OMA.S_mo_265071 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_265071.main := by
  intro k _ C _ _ _ shift tau _ _ finiteHom serre
  let e : ∀ Y X : C, (Y ⟶ tau.functor.obj X) ≃ₗ[k]
      (shift.functor.obj Y ⟶ shift.functor.obj (tau.functor.obj X)) := fun Y X =>
    LinearEquiv.ofBijective (shift.functor.mapLinearMap k)
      ⟨shift.functor.map_injective, shift.functor.map_surjective⟩
  let P : ∀ X Y : C, (X ⟶ shift.functor.obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ tau.functor.obj X) :=
    fun X Y => (serre.pairing X (shift.functor.obj Y)).trans (e Y X).dualMap
  refine ⟨⟨P, ?_⟩, ?_⟩
  · intro X X' Y Y' a b f g
    simp only [P, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [serre.natural]
    simp [e, Functor.mapLinearMap]
  · intro X Y
    have := finiteHom Y (tau.functor.obj X)
    exact ⟨(P X Y).trans (LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq)⟩
