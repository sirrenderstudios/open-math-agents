-- Upstream: statements/mo-255272.lean (declaration OMA.S_mo_255272.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_255272
import Mathlib

open OMA.S_mo_255272

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  have hker : ∀ x, x ∈ (LinearMap.range Q.toLinearMap)ᗮ ↔ x ∈ LinearMap.ker Q.toLinearMap := by
    intro x
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      have : inner ℝ (Q x) (Q x) = 0 := by
        rw [← hQ]; exact (by simpa [real_inner_comm] using h (Q (Q x)) ⟨Q x, rfl⟩)
      simpa using this
    · intro h u hu
      obtain ⟨y, rfl⟩ := hu
      simp only [ContinuousLinearMap.coe_coe]
      rw [hQ]
      have : Q x = 0 := h
      simp [this]
  refine ⟨?_, ?_, ?_⟩
  · ext x; exact hker x
  · intro x hx y hy
    rw [Submodule.mem_orthogonal] at hx
    rw [← hQ]
    have : Q y = 0 := hy
    simp [this]
  · intro x y hxy
    have h0 : x.1 - y.1 ∈ LinearMap.ker Q.toLinearMap := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      exact sub_eq_zero.mpr hxy
    have h1 : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ x.2 y.2
    have := Submodule.inf_orthogonal_eq_bot (LinearMap.ker Q.toLinearMap)
    have h2 : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap ⊓ (LinearMap.ker Q.toLinearMap)ᗮ) := ⟨h0, h1⟩
    rw [this] at h2
    exact Subtype.ext (sub_eq_zero.mp h2)
