-- Upstream: statements/mo-404184.lean (declaration OMA.S_mo_404184.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_404184
import Mathlib

open OMA.S_mo_404184

theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  refine ⟨fun d => ?_, ?_, ?_⟩
  · simp only [gerstenhaber10, sub_eq_zero]
    constructor
    · intro h a b; exact (h a b).symm
    · intro h a b; exact (h a b).symm
  · intro d₁ d₂ h1 h2 a b
    have e1 : ∀ a b, d₁ (m a b) = m (d₁ a) b + m a (d₁ b) := fun a b =>
      (sub_eq_zero.mp (h1 a b)).symm
    have e2 : ∀ a b, d₂ (m a b) = m (d₂ a) b + m a (d₂ b) := fun a b =>
      (sub_eq_zero.mp (h2 a b)).symm
    simp only [gerstenhaber10, commBracket, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      LinearMap.sub_apply, e1, e2, map_add, LinearMap.add_apply]
    abel
  · intro d₁ d₂ d₃
    ext x
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_sub]
    abel
