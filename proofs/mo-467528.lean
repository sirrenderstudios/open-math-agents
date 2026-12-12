-- Upstream: statements/mo-467528.lean (declaration OMA.S_mo_467528.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_467528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  intro G K _ m χ
  have sub : ∀ z₁ z₂ : Fin (m + 1) → K, (∀ i, z₂ i ≠ 0 → z₁ i ≠ 0) →
      OMA.S_mo_467528.projStab χ z₁ ⊆ OMA.S_mo_467528.projStab χ z₂ := by
    rintro z₁ z₂ h g ⟨c, hc, hg⟩
    refine ⟨c, hc, fun i => ?_⟩
    by_cases h2 : z₂ i = 0
    · simp [h2]
    · have e : χ i g = c := mul_right_cancel₀ (h i h2) (hg i)
      rw [e]
  have part1 : ∀ z₁ z₂ : Fin (m + 1) → K, (∀ i, z₁ i ≠ 0 ↔ z₂ i ≠ 0) →
      OMA.S_mo_467528.projStab χ z₁ = OMA.S_mo_467528.projStab χ z₂ :=
    fun z₁ z₂ h => (sub z₁ z₂ fun i => (h i).2).antisymm (sub z₂ z₁ fun i => (h i).1)
  refine ⟨part1, fun S hS => ?_⟩
  classical
  let sp : (Fin (m + 1) → K) → Finset (Fin (m + 1)) := fun z => Finset.univ.filter fun i => z i ≠ 0
  let F : Set G → Finset (Fin (m + 1)) := fun H =>
    if h : ∃ z : Fin (m + 1) → K, z ≠ 0 ∧ H = OMA.S_mo_467528.projStab χ z then sp h.choose else ∅
  have hmaps : ∀ H ∈ S, F H ∈ (Finset.univ : Finset (Fin (m + 1))).powerset.erase ∅ := by
    intro H hH
    have h := hS H hH
    simp only [F, dif_pos h]
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    obtain ⟨hz, -⟩ := h.choose_spec
    intro he
    apply hz
    funext i
    by_contra hi
    simp only [Pi.zero_apply] at hi
    have hm : i ∈ sp h.choose := by simp [sp, hi]
    rw [he] at hm
    simp at hm
  have hinj : Set.InjOn F S := by
    intro H₁ h₁ H₂ h₂ he
    have a := hS H₁ h₁
    have b := hS H₂ h₂
    simp only [F, dif_pos a, dif_pos b] at he
    refine a.choose_spec.2.trans ((part1 _ _ fun i => ?_).trans b.choose_spec.2.symm)
    have := Finset.ext_iff.1 he i
    simpa [sp] using this
  have hcard := Finset.card_le_card_of_injOn F (fun H hH => hmaps H hH) hinj
  rw [Finset.card_erase_of_mem (Finset.mem_powerset.2 (Finset.empty_subset _)),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hcard
  have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  exact ⟨hcard, by omega⟩
