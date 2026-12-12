-- Upstream: statements/mo-322175.lean (declaration OMA.S_mo_322175.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_322175
import Mathlib

open OMA.S_mo_322175

theorem OMA.solution : type_of% @OMA.S_mo_322175.main := by
  intro G _ _ p _ P Q hQ hle x hx
  have h := hQ.inf_normalizer_sylow P
  have hm : x ∈ Q ⊓ Subgroup.normalizer (P : Set G) := ⟨hx, hle hx⟩
  rw [h] at hm
  exact hm.2
