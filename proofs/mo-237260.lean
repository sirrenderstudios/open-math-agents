-- Upstream: statements/mo-237260.lean (declaration OMA.S_mo_237260.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237260
import Mathlib

open OMA.S_mo_237260

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ dA_star dA P B_A c ε DeltaA LB hε hεc hker hdec hcoer hP
  have h3 : ∀ β, LB β = DeltaA β + P (dA_star β) := fun β => by
    simp only [LB, DeltaA, LinearMap.comp_apply, LinearMap.add_apply]
  have hco : ∀ β ∈ B_A, (c - ε) * ‖β‖ ≤ ‖LB β‖ := by
    intro β hβ
    have h1 := hcoer β hβ
    have h2 := hP β hβ
    have h4 : ‖DeltaA β‖ ≤ ‖LB β‖ + ‖P (dA_star β)‖ := by
      rw [h3]
      simpa using norm_sub_le (DeltaA β + P (dA_star β)) (P (dA_star β))
    nlinarith
  have hinj : ∀ β ∈ B_A, LB β = 0 → β = 0 := by
    intro β hβ h
    have h5 := hco β hβ
    rw [h, norm_zero] at h5
    have h6 : ‖β‖ ≤ 0 := by nlinarith [norm_nonneg β]
    exact norm_le_zero_iff.mp h6
  have hz : ∀ β, β ∈ LinearMap.ker DeltaA → LB β = 0 := by
    intro β hβ
    rw [hker, LinearMap.mem_ker] at hβ
    simp only [LB, LinearMap.comp_apply, hβ, map_zero]
  refine ⟨?_, hco, hinj⟩
  ext β
  constructor
  · intro h
    rw [LinearMap.mem_ker] at h
    obtain ⟨β0, h0, β1, h1, rfl⟩ := hdec β
    have h7 : LB β1 = 0 := by
      rw [map_add, hz β0 h0, zero_add] at h
      exact h
    rw [hinj β1 h1 h7, add_zero]
    exact h0
  · intro h
    exact LinearMap.mem_ker.2 (hz β h)
