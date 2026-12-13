-- Upstream: statements/mo-350049.lean (declaration OMA.S_mo_350049.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_350049
import Mathlib

open OMA.S_mo_350049

theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  intro F₁ F₂ _ _ _ _
  constructor
  · rintro ⟨e⟩
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_units, Nat.card_units] at h
    have p1 : 0 < Nat.card F₁ := Nat.card_pos
    have p2 : 0 < Nat.card F₂ := Nat.card_pos
    have hc : Fintype.card F₁ = Fintype.card F₂ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      omega
    exact ⟨FiniteField.ringEquivOfCardEq hc⟩
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩
