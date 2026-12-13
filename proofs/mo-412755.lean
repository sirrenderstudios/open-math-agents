-- Upstream: statements/mo-412755.lean (declaration OMA.S_mo_412755.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_412755
import Mathlib

open OMA.S_mo_412755

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨MulAction.mem_orbit_self, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, MulAction.mem_orbit_self x⟩
  · intro x y
    by_cases h : Disjoint (MulAction.orbit G x) (MulAction.orbit G y)
    · exact Or.inr h
    · left
      rw [Set.not_disjoint_iff] at h
      obtain ⟨z, hx, hy⟩ := h
      exact (MulAction.orbit_eq_iff.mpr hx).symm.trans (MulAction.orbit_eq_iff.mpr hy)
