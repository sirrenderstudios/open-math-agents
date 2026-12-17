-- Upstream: statements/mo-285768.lean (declaration OMA.S_mo_285768.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_285768
import Mathlib

open OMA.S_mo_285768

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  refine ⟨?_, ?_⟩
  · have : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
    exact ⟨⟩
  · intro hX
    have hs : Function.Surjective f.base := f.surjective
    have hc : Continuous f.base := f.base.hom.continuous
    exact hs.connectedSpace hc
