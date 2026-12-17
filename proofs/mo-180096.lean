-- Upstream: statements/mo-180096.lean (declaration OMA.S_mo_180096.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_180096
import Mathlib

open OMA.S_mo_180096

theorem OMA.solution : type_of% @OMA.S_mo_180096.main := by
  intro I R _ V _ _ D g
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i s hs => ?_, fun i j h v => ?_⟩
    · rw [h2 _ _ s hs, h1]
    · obtain ⟨e, he, he'⟩ := D.eval i j
      rw [← he', ← h3, ← h2 _ _ e he, he']
  · rintro ⟨e1, e2⟩
    have nat : ∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v) := by
      intro i j f hf v
      obtain ⟨s, hs, hs'⟩ := D.sectionOf i j f hf
      have := e2 i j (s (D.eps 1)) v
      rw [e1 _ s hs, hs'] at this
      exact this.symm
    refine ⟨?_, nat, fun i j v w => ?_⟩
    · obtain ⟨s, hs, hs'⟩ := D.identitySection
      have := e1 _ s hs
      rwa [hs'] at this
    · obtain ⟨c, hc, hc'⟩ := D.curry i j
      have := e2 j (D.prod i j) (c v) w
      rw [nat _ _ c hc, hc', hc'] at this
      exact this.symm
