import OMAStatements.S_mo_464512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464512.main := by
  intro k A _ _ _ D₁ D₂ D₃ h₁ h₂
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · unfold OMA.S_mo_464512.IsDerivation at h₁ h₂
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply, h₁, h₂, map_add]
    noncomm_ring
  · simp [OMA.S_mo_464512.comm]
  · ext a
    simp only [OMA.S_mo_464512.comm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_sub, LinearMap.zero_apply]
    abel
