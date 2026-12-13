-- Upstream: statements/mo-285931.lean (declaration OMA.S_mo_285931.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_285931
import Mathlib

open OMA.S_mo_285931

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  intro α
  constructor
  · intro hf s hs
    refine ⟨fun e => ?_⟩
    have h1 : Nat.card α = s.ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr e
    have h2 : s.ncard < (Set.univ : Set α).ncard := Set.ncard_lt_ncard hs Set.finite_univ
    rw [Set.ncard_univ] at h2
    omega
  · intro h
    by_contra hnf
    rw [not_finite_iff_infinite] at hnf
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    have h1 : Cardinal.mk ({a} : Set α) < Cardinal.mk α := by
      rw [Cardinal.mk_singleton]
      exact lt_of_lt_of_le Cardinal.one_lt_aleph0 (Cardinal.aleph0_le_mk α)
    have h2 := Cardinal.mk_compl_of_infinite ({a} : Set α) h1
    obtain ⟨e⟩ := Cardinal.eq.1 h2.symm
    have hs : ({a} : Set α)ᶜ ⊂ Set.univ := by
      rw [Set.ssubset_univ_iff]
      intro h'
      have : a ∈ ({a} : Set α)ᶜ := by rw [h']; trivial
      exact this rfl
    exact (h _ hs).false e
