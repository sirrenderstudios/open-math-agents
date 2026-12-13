-- Upstream: statements/mo-255272.lean (declaration OMA.S_mo_255272.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_255272
import Mathlib

open OMA.S_mo_255272

theorem OMA.solution : type_of% @OMA.S_mo_255272.main := by
  intro U _ _ _ Q hQ
  have h1 : (LinearMap.range Q.toLinearMap)ᗮ = LinearMap.ker Q.toLinearMap := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    constructor
    · intro h
      have h0 := h (Q (Q x)) ⟨Q x, rfl⟩
      rw [hQ] at h0
      exact inner_self_eq_zero.mp h0
    · rintro h _ ⟨y, rfl⟩
      show inner ℝ (Q y) x = 0
      rw [hQ, show Q x = 0 from h, inner_zero_right]
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← hQ, show Q u = 0 from hu, inner_zero_left]
  · intro x y hxy
    have hxy' : Q x.1 = Q y.1 := hxy
    have hk : x.1 - y.1 ∈ LinearMap.ker Q.toLinearMap := by
      rw [LinearMap.mem_ker]
      show Q (x.1 - y.1) = 0
      rw [map_sub, hxy', sub_self]
    have hp : x.1 - y.1 ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.sub_mem _ x.2 y.2
    have h0 : x.1 - y.1 = 0 := inner_self_eq_zero.mp (hp _ hk)
    exact Subtype.ext (sub_eq_zero.mp h0)
