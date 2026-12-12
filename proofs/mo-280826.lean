-- Upstream: statements/mo-280826.lean (declaration OMA.S_mo_280826.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_280826
import Mathlib

open OMA.S_mo_280826

theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f _
  haveI : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨Polynomial.SplittingField.splits f⟩
  have inj := Polynomial.Gal.galActionHom_injective f f.SplittingField
  rw [Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
  refine (Subgroup.card_subgroup_dvd_card _).trans ?_
  rw [Nat.card_perm]
  exact Nat.factorial_dvd_factorial (by
    rw [Nat.card_coe_set_eq]
    exact Polynomial.ncard_rootSet_le f f.SplittingField)
