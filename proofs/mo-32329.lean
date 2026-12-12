-- Upstream: statements/mo-32329.lean (declaration OMA.S_mo_32329.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_32329
import Mathlib

open OMA.S_mo_32329

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  intro S e
  have hmem : ∀ i : Fin S.card, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hrange : ∀ x ∈ S, ∃ i : Fin S.card, e i = x := by
    intro x hx
    have : x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  constructor
  · intro _
    refine ⟨(Finset.univ.filter fun i : Fin S.card => Even i.val).image e,
      (Finset.univ.filter fun i : Fin S.card => ¬ Even i.val).image e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, hab⟩ := hx'
      have := e.injective hab
      subst this
      exact hb ha
    · ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact hmem a
      · intro hx
        obtain ⟨i, rfl⟩ := hrange x hx
        by_cases hi : Even i.val
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr ⟨i, hi, rfl⟩
    · intro h
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨0, h⟩, ⟨0, rfl⟩, rfl⟩
    · intro h
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨_, ?_, rfl⟩
      simp only [Nat.not_even_iff_odd]
      have := ‹Even S.card›
      rw [Nat.even_iff] at this
      rw [Nat.odd_iff]
      omega
    · intro i h
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, hae⟩
        have := e.injective hae
        have hv : a.val = i := congrArg Fin.val this
        exact ⟨⟨i + 1, h⟩, by rw [hv] at ha; simpa [Nat.even_add_one] using ha, rfl⟩
      · rintro ⟨a, ha, hae⟩
        have := e.injective hae
        have hv : a.val = i + 1 := congrArg Fin.val this
        exact ⟨⟨i, Nat.lt_of_succ_lt h⟩, by
          rw [hv] at ha; simpa [Nat.even_add_one] using ha, rfl⟩
  · rintro ⟨S₁, S₂, hd, hu, h0, hl, halt⟩
    have hx : ∀ i : Fin S.card, (e i ∈ S₁ ↔ ¬ e i ∈ S₂) := by
      intro i
      have hi : e i ∈ S₁ ∪ S₂ := by rw [hu]; exact hmem i
      rw [Finset.mem_union] at hi
      constructor
      · intro h1 h2
        exact Finset.disjoint_left.mp hd h1 h2
      · intro h2
        exact hi.resolve_right h2
    have key : ∀ (i : ℕ) (h : i < S.card), e ⟨i, h⟩ ∈ S₁ ↔ Even i := by
      intro i
      induction i with
      | zero => intro h; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => h0 h⟩
      | succ k ih =>
        intro h
        have h1 := halt k h
        rw [hx ⟨k + 1, h⟩, ← h1, ih (Nat.lt_of_succ_lt h), Nat.even_add_one]
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · have h1 := hl h
      have h2 := (hx ⟨S.card - 1, Nat.sub_lt h Nat.one_pos⟩).not.mpr (not_not.mpr h1)
      have h3 := key (S.card - 1) (Nat.sub_lt h Nat.one_pos)
      rw [h3] at h2
      rw [Nat.not_even_iff_odd] at h2
      rw [Nat.odd_iff] at h2
      rw [Nat.even_iff]
      omega
