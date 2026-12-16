-- Upstream: statements/mo-305009.lean (declaration OMA.S_mo_305009.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_305009
import Mathlib

open OMA.S_mo_305009

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  refine ⟨(StarAlgebra.elemental ℂ (1 : A)).toNonUnitalStarSubalgebra, ?_, ?_, ?_⟩
  · exact StarAlgebra.elemental.isClosed ℂ (1 : A)
  · intro x hx y hy
    have h := mul_comm (⟨x, hx⟩ : StarAlgebra.elemental ℂ (1 : A)) ⟨y, hy⟩
    exact congrArg Subtype.val h
  · refine ⟨pure 1, Filter.IsApproximateUnit.pure_one A, ?_⟩
    rw [Filter.mem_pure]
    exact (StarAlgebra.elemental ℂ (1 : A)).one_mem
