-- Upstream: statements/mo-510493.lean (declaration OMA.S_mo_510493.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_510493
import Mathlib

open OMA.S_mo_510493

theorem OMA.solution : type_of% @OMA.S_mo_510493.main := by
  intro G k A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hu hf hg finj gsurj hex
  refine ⟨fun a ha h => by rw [← hf, ha], fun b hb => ⟨fun h0 => ?_, ?_⟩, fun c hc => ?_⟩
  · obtain ⟨a, rfl⟩ := (hex b).1 h0
    exact ⟨a, fun h => finj (by rw [hf, hb]), rfl⟩
  · rintro ⟨a, -, rfl⟩; exact (hex _).2 ⟨a, rfl⟩
  · obtain ⟨b0, rfl⟩ := gsurj c
    refine ⟨((hu.unit⁻¹ : kˣ) : k) • ∑ h : G, h • b0, fun h' => ?_, ?_⟩
    · rw [smul_comm h' (((hu.unit⁻¹ : kˣ) : k)), Finset.smul_sum]
      congr 1
      simp only [smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft h') _ _ (fun _ => rfl)
    · rw [map_smul, map_sum]
      simp only [hg, hc, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hu.val_inv_mul, one_smul]
