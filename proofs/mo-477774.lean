-- Upstream: statements/mo-477774.lean (declaration OMA.S_mo_477774.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_477774
import Mathlib

open OMA.S_mo_477774

theorem OMA.solution : type_of% @OMA.S_mo_477774.main := by
  have ext : ∀ {X Y : Type} (R S : ParBij X Y), R.rel = S.rel → R = S := by
    intro X Y R S h
    obtain ⟨r, _, _⟩ := R
    obtain ⟨s, _, _⟩ := S
    subst h
    rfl
  have hE : ∀ {X Y : Type} (R : ParBij X Y) (x x' : X),
      (∃ y, R.rel x y ∧ R.rel x' y) ↔ (x = x' ∧ ∃ y, R.rel x y) := by
    intro X Y R x x'
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨R.injective _ _ _ h1 h2, y, h1⟩
    · rintro ⟨rfl, y, h⟩
      exact ⟨y, h, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y R
    apply ext
    funext x z
    apply propext
    simp [pbComp, pbId]
  · intro X Y R
    apply ext
    funext x z
    apply propext
    simp [pbComp, pbId]
  · intro W X Y Z R S T
    apply ext
    funext x z
    apply propext
    simp only [pbComp]
    constructor
    · rintro ⟨y, ⟨w, h1, h2⟩, h3⟩
      exact ⟨w, h1, y, h2, h3⟩
    · rintro ⟨w, h1, y, h2, h3⟩
      exact ⟨y, ⟨w, h1, h2⟩, h3⟩
  · intro X Y R
    rfl
  · intro X
    apply ext
    funext x z
    apply propext
    simp only [pbDagger, pbId]
    exact eq_comm
  · intro X Y Z R S
    apply ext
    funext z x
    apply propext
    simp only [pbComp, pbDagger]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨y, h2, h1⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨y, h2, h1⟩
  · intro X Y R
    apply ext
    funext x z
    apply propext
    simp only [pbComp, pbDagger]
    constructor
    · rintro ⟨x', ⟨y, h1, h2⟩, h3⟩
      rw [R.functional x' z y h3 h2]
      exact h1
    · intro h
      exact ⟨x, ⟨z, h, h⟩, h⟩
  · intro X Y Z R S
    apply ext
    funext x w
    apply propext
    simp only [pbComp, pbDagger, hE]
    constructor
    · rintro ⟨m, ⟨rfl, h1⟩, rfl, h2⟩
      exact ⟨x, ⟨rfl, h2⟩, rfl, h1⟩
    · rintro ⟨m, ⟨rfl, h1⟩, rfl, h2⟩
      exact ⟨x, ⟨rfl, h2⟩, rfl, h1⟩
