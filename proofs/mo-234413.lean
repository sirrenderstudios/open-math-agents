-- Upstream: statements/mo-234413.lean (declaration OMA.S_mo_234413.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_234413
import Mathlib

open OMA.S_mo_234413

theorem OMA.solution : type_of% @OMA.S_mo_234413.main := by
  intro G _ S h1 h2 h3
  have hmem : ∀ g : G, ∃ l : List G, l.length = wordNorm S g ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
    intro g
    obtain ⟨l, hl1, hl2⟩ := h3 g
    exact Nat.sInf_mem (s := {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g})
      ⟨l.length, l, rfl, hl1, hl2⟩
  have hle : ∀ l : List G, (∀ x ∈ l, x ∈ S) → wordNorm S l.prod ≤ l.length := by
    intro l hl
    exact Nat.sInf_le ⟨l, rfl, hl, rfl⟩
  have hinv : ∀ g : G, wordNorm S g⁻¹ ≤ wordNorm S g := by
    intro g
    obtain ⟨l, hl, hS, hp⟩ := hmem g
    have := hle ((l.map (fun x => x⁻¹)).reverse) (by
      intro x hx
      simp only [List.mem_reverse, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h1 y (hS y hy))
    rw [← List.prod_inv_reverse, hp] at this
    simpa [hl] using this
  have hconj : ∀ g k : G, wordNorm S (k * g * k⁻¹) ≤ wordNorm S g := by
    intro g k
    obtain ⟨l, hl, hS, hp⟩ := hmem g
    have := hle (l.map (fun x => k * x * k⁻¹)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h2 y (hS y hy) k)
    have e : (l.map (fun x => k * x * k⁻¹)).prod = k * g * k⁻¹ := by
      have h := (map_list_prod (MulAut.conj k) l).symm
      rw [hp] at h
      exact h
    rw [e] at this
    simpa [hl] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h0
      obtain ⟨l, hl, _, hp⟩ := hmem g
      rw [h0] at hl
      rw [← hp, List.eq_nil_of_length_eq_zero hl]
      rfl
    · rintro rfl
      have := hle [] (by simp)
      simpa using this
  · intro g
    exact le_antisymm (hinv g) (by simpa using hinv g⁻¹)
  · intro g h
    obtain ⟨l₁, hl₁, hS₁, hp₁⟩ := hmem g
    obtain ⟨l₂, hl₂, hS₂, hp₂⟩ := hmem h
    have := hle (l₁ ++ l₂) (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      exacts [hS₁ x hx, hS₂ x hx])
    rw [List.prod_append, hp₁, hp₂, List.length_append, hl₁, hl₂] at this
    exact this
  · intro g h
    refine le_antisymm (hconj g h) ?_
    have := hconj (h * g * h⁻¹) h⁻¹
    have e : h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g := by group
    rwa [e] at this
