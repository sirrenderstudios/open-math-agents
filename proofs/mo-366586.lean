-- Upstream: statements/mo-366586.lean (declaration OMA.S_mo_366586.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_366586
import Mathlib

open OMA.S_mo_366586

theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro HX HN HQ _ _ _ α β δ h1 h2 h3 hQ
  have hinj : ∀ (i : ℕ) (f : HX i →+ HN i), f.ker = ⊥ → Function.Injective f := fun i f h =>
    (injective_iff_map_eq_zero f).2 fun x hx => by
      have : x ∈ f.ker := hx
      rw [h] at this
      simpa using this
  have a2 : ∀ k : ℕ, Function.Bijective (α (k + 2)) := by
    intro k
    have hd : (δ (k + 1)).range = (α (k + 2)).ker := h3 (k + 1)
    have hb : (α (k + 2)).range = (β (k + 2)).ker := h1 (k + 2)
    have hs : Subsingleton (HQ (k + 1)) := hQ (k + 1) (by omega)
    have hs2 : Subsingleton (HQ (k + 2)) := hQ (k + 2) (by omega)
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have : x ∈ (α (k + 2)).ker := hx
      rw [← hd] at this
      obtain ⟨y, rfl⟩ := this
      rw [Subsingleton.elim y 0, map_zero]
    · intro z
      have : z ∈ (β (k + 2)).ker := by
        show β (k + 2) z = 0
        exact Subsingleton.elim _ _
      rw [← hb] at this
      exact this
  have s1 : Function.Surjective (α 1) → True := fun _ => trivial
  have hq1 : Subsingleton (HQ 1) := hQ 1 le_rfl
  have sur1 : (α 1).range = ⊤ := by
    rw [h1 1, eq_top_iff]
    intro z _
    show β 1 z = 0
    exact Subsingleton.elim _ _
  have hd0 : (δ 0).range = (α 1).ker := h3 0
  have hdinj : Function.Surjective (α 0) → Function.Injective (δ 0) := by
    intro hs
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have : y ∈ (δ 0).ker := hy
    rw [← h2 0] at this
    obtain ⟨z, rfl⟩ := this
    obtain ⟨x, rfl⟩ := hs z
    have : β 0 (α 0 x) = 0 := by
      have hm : α 0 x ∈ (α 0).range := ⟨x, rfl⟩
      rw [h1 0] at hm
      exact hm
    exact this
  refine ⟨fun i hi => ?_, fun hs => ⟨hdinj hs, fun z => ?_, hd0.symm⟩, fun hs hN hQ0 => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact a2 k
  · have : z ∈ (α 1).range := by rw [sur1]; trivial
    exact this
  · have hi := hdinj hs
    refine ⟨⟨hi, ?_⟩, ?_⟩
    · intro z
      have : z ∈ (δ 0).range := by
        rw [hd0]
        show α 1 z = 0
        exact Subsingleton.elim _ _
      exact this
    · intro hα
      obtain ⟨y, hy⟩ := exists_ne (0 : HQ 0)
      have h0 : δ 0 y ∈ (α 1).ker := by rw [← hd0]; exact ⟨y, rfl⟩
      have : δ 0 y = 0 := hα (by rw [map_zero]; exact h0)
      exact hy (hi (by rw [this, map_zero]))
