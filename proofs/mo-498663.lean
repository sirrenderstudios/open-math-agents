-- Upstream: statements/mo-498663.lean (declaration OMA.S_mo_498663.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_498663
import Mathlib

open OMA.S_mo_498663

theorem OMA.solution : type_of% @OMA.S_mo_498663.main := by
  intro E _
  have key : ∀ z₁ z₂ : E, z₁ ∈ Subgroup.center E → z₂ ∈ Subgroup.center E → ∀ e₁ e₂ : E,
      (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
    intro z₁ z₂ h₁ h₂ e₁ e₂
    have hx₁ : ∀ g : E, z₁ * g * z₁⁻¹ = g := fun g => by
      rw [← Subgroup.mem_center_iff.1 h₁ g, mul_inv_cancel_right]
    have hx₂ : ∀ g : E, z₂ * g * z₂⁻¹ = g := fun g => by
      rw [← Subgroup.mem_center_iff.1 h₂ g, mul_inv_cancel_right]
    calc (z₁ * e₁) * (z₂ * e₂) * (z₁ * e₁)⁻¹ * (z₂ * e₂)⁻¹
        = (z₁ * (e₁ * (z₂ * e₂) * e₁⁻¹) * z₁⁻¹) * (z₂ * e₂)⁻¹ := by group
      _ = (e₁ * (z₂ * e₂) * e₁⁻¹) * (z₂ * e₂)⁻¹ := by rw [hx₁]
      _ = e₁ * (z₂ * (e₂ * e₁⁻¹ * e₂⁻¹) * z₂⁻¹) := by group
      _ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by rw [hx₂]; group
  refine ⟨key, fun a b => a.out * b.out * a.out⁻¹ * b.out⁻¹, fun e₁ e₂ => ?_⟩
  obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₁
  obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center E) e₂
  show (QuotientGroup.mk e₁ : E ⧸ Subgroup.center E).out * (QuotientGroup.mk e₂ : E ⧸ Subgroup.center E).out *
    (QuotientGroup.mk e₁ : E ⧸ Subgroup.center E).out⁻¹ * (QuotientGroup.mk e₂ : E ⧸ Subgroup.center E).out⁻¹ = _
  rw [hh₁, hh₂]
  have c₁ := Subgroup.mem_center_iff.1 h₁.2 e₁
  have c₂ := Subgroup.mem_center_iff.1 h₂.2 e₂
  rw [c₁, c₂]
  exact key _ _ h₁.2 h₂.2 e₁ e₂
