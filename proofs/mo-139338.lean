-- Upstream: statements/mo-139338.lean (declaration OMA.S_mo_139338.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_139338
import Mathlib

open OMA.S_mo_139338

theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hU, hW, hc⟩
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hu' : (U.projection W hc) u = u := Submodule.projection_apply_of_mem_left hc hu
    have hw' : (U.projection W hc) w = 0 := Submodule.projection_apply_of_mem_right hc hw
    refine ⟨U.projection W hc, Submodule.isIdempotentElem_projection hc, ?_, ?_⟩
    · intro h
      have := LinearMap.congr_fun h u
      simp [hu'] at this
      exact hu0 this
    · intro h
      have := LinearMap.congr_fun h w
      simp [hw'] at this
      exact hw0 this.symm
  · rintro ⟨e, he, h0, h1⟩
    have hi : IsIdempotentElem e := he
    refine ⟨LinearMap.range e, LinearMap.ker e, ?_, ?_, LinearMap.IsIdempotentElem.isCompl hi⟩
    · intro h
      exact h0 (LinearMap.range_eq_bot.mp h)
    · intro h
      apply h1
      refine LinearMap.ext fun x => ?_
      have : e (e x - x) = 0 := by
        rw [map_sub]
        have := LinearMap.congr_fun he x
        simp only [Module.End.mul_apply] at this
        rw [this, sub_self]
      have hk : e x - x ∈ LinearMap.ker e := this
      rw [h] at hk
      have := (Submodule.mem_bot R).mp hk
      simpa [sub_eq_zero] using this
