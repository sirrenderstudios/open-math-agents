-- Upstream: statements/mo-498723.lean (declaration OMA.S_mo_498723.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_498723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498723.main := by
  intro R zero strict hirr hdich
  ext x
  simp only [Set.mem_setOf_eq, not_not]
  constructor
  · rintro rfl
    exact ⟨hirr _, hirr _⟩
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases hdich x hx with h | h
    · exact h2 h
    · exact h1 h
