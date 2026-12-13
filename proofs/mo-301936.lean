-- Upstream: statements/mo-301936.lean (declaration OMA.S_mo_301936.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_301936
import Mathlib

open OMA.S_mo_301936

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  intro θ'
  have hθ' : ∀ x, θ' x = h * θ x * h⁻¹ := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [MonoidHom.mem_ker, hθ']
    constructor
    · intro hx
      have e : θ x = h⁻¹ * (h * θ x * h⁻¹) * h := by group
      rw [e, hx]
      group
    · intro hx
      rw [hx]
      group
  · constructor
    · intro hi x y hxy
      apply hi
      rw [hθ', hθ', hxy]
    · intro hi x y hxy
      apply hi
      rw [hθ', hθ'] at hxy
      exact mul_left_cancel (mul_right_cancel hxy)
  · apply Abelianization.hom_ext
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, Abelianization.map_of, hθ']
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  · intro K _ ρ x
    rw [hθ']
    simp
  · intro g
    ext x
    simp [MulAut.conj_apply]
