-- Upstream: statements/mo-249091.lean (declaration OMA.S_mo_249091.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_249091
import Mathlib

open OMA.S_mo_249091

theorem OMA.solution : type_of% @OMA.S_mo_249091.main := by
  refine ⟨fun G _ σ hσ => ?_, fun G _ _ σ hl hr h => ?_⟩
  · have key : ∀ a b : G, a * (σ a)⁻¹ = b * (σ b)⁻¹ ↔ a⁻¹ * b ∈ fixedSubgroup σ := by
      intro a b
      show _ ↔ σ (a⁻¹ * b) = a⁻¹ * b
      rw [map_mul, map_inv]
      constructor
      · intro h
        calc (σ a)⁻¹ * σ b = a⁻¹ * (a * (σ a)⁻¹) * σ b := by group
        _ = a⁻¹ * (b * (σ b)⁻¹) * σ b := by rw [h]
        _ = a⁻¹ * b := by group
      · intro h
        calc a * (σ a)⁻¹ = a * ((σ a)⁻¹ * σ b) * (σ b)⁻¹ := by group
        _ = a * (a⁻¹ * b) * (σ b)⁻¹ := by rw [h]
        _ = b * (σ b)⁻¹ := by group
    refine ⟨Quotient.lift (fun g : G => g * (σ g)⁻¹)
      (fun a b hab => (key a b).2 (QuotientGroup.leftRel_apply.1 hab)), fun g => rfl, ?_,
      fun h g => ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((key a b).1 hab))
    · show h * g * (σ (h * g))⁻¹ = h * (g * (σ g)⁻¹) * (σ h)⁻¹
      rw [map_mul]
      group
  · exact Isometry.of_dist_eq fun x y => by rw [hr, hl]
