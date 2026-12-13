-- Upstream: statements/mo-344807.lean (declaration OMA.S_mo_344807.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_344807
import Mathlib

open OMA.S_mo_344807

theorem OMA.solution : type_of% @OMA.S_mo_344807.main := by
  constructor
  · intro k K V _ _ _ _ _ _ _ _ hadd hsm
    have h0 : ∀ σ : K ≃ₐ[k] K, σ • (0 : V) = 0 := fun σ => by
      have h := hadd σ 0 0
      rw [add_zero] at h
      simpa using h
    refine ⟨{ carrier := {v | ∀ σ : K ≃ₐ[k] K, σ • v = v}, add_mem' := ?_, zero_mem' := h0, smul_mem' := ?_ }, fun v => Iff.rfl⟩
    · intro a b ha hb σ
      rw [hadd, ha σ, hb σ]
    · intro c v hv σ
      rw [← algebraMap_smul K c v, hsm, AlgEquiv.commutes, hv σ]
  · intro k K V W _ _ _ _ _ _ _ _ _ f hf v hv σ
    rw [← hf, hv σ]
