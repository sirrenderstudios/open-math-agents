import OMAStatements.S_mo_187535

-- Upstream: statements/mo-187535.lean (declaration OMA.S_mo_187535.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_187535 in
theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun X ρ σ τ => ⟨?_, ?_⟩, ?_⟩
  · rintro a b ⟨c, hρ, hst⟩ d
    rcases hst d with h | h
    · exact Or.inl ⟨c, hρ, h⟩
    · exact Or.inr h
  · rintro a b ⟨c, hst, hτ⟩ d
    rcases hst d with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hτ⟩
  · refine ⟨fun x y => x = false ∧ y = false, fun _ y => y = false, fun _ _ => True, ?_⟩
    intro H
    rcases H false false ⟨false, ⟨rfl, rfl⟩, fun d => by cases d <;> simp⟩ true with
      ⟨e, ⟨_, he⟩, h⟩ | ⟨e, ⟨h, _⟩, _⟩
    · subst he; exact Bool.false_ne_true h.symm
    · exact Bool.noConfusion h
