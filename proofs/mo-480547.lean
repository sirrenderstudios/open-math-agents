-- Upstream: statements/mo-480547.lean (declaration OMA.S_mo_480547.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_480547
import Mathlib

open OMA.S_mo_480547

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := by
  have lin : ∀ f : ℝ →+ ℝ, Continuous f → ∀ c x : ℝ, f (c * x) = c * f x := by
    intro f hf c x
    have h := (f.toRealLinearMap hf).map_smul c x
    simpa using h
  refine ⟨lin, ?_⟩
  intro f hf x
  by_contra hx
  have hl := lin ((Rat.castHom ℝ).toAddMonoidHom.comp f) hf (Real.sqrt 2 / ((f x : ℚ) : ℝ)) x
  have hgx : ((f x : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hx
  have h2 : ((f (Real.sqrt 2 / ((f x : ℚ) : ℝ) * x) : ℚ) : ℝ) = Real.sqrt 2 := by
    have h3 : ((f (Real.sqrt 2 / ((f x : ℚ) : ℝ) * x) : ℚ) : ℝ) = Real.sqrt 2 / ((f x : ℚ) : ℝ) * ((f x : ℚ) : ℝ) := hl
    rw [h3, div_mul_cancel₀ _ hgx]
  exact irrational_sqrt_two ⟨_, h2⟩
