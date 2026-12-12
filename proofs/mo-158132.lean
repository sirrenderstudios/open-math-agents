-- Upstream: statements/mo-158132.lean (declaration OMA.S_mo_158132.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_158132
import Mathlib

open OMA.S_mo_158132

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  refine ⟨fun X _ _ Φ hΦ a b => ?_, Rat.denseRange_cast, (Set.countable_range _).measure_zero _⟩
  intro S
  have hc : IsClosed S := by
    haveI : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have h1 : IsClosed {p : Set.Icc a b × X | Φ ((p.1 : ℝ), p.2) = p.2} :=
      isClosed_eq (hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        continuous_snd
    have h2 : S = Prod.snd '' {p : Set.Icc a b × X | Φ ((p.1 : ℝ), p.2) = p.2} := by
      refine Set.ext fun x => ⟨?_, ?_⟩
      · rintro ⟨t, ht, h⟩
        exact ⟨(⟨t, ht⟩, x), h, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, p.1.2, hp⟩
    rw [h2]
    exact isClosedMap_snd_of_compactSpace _ h1
  refine ⟨hc, fun hd x => ?_⟩
  have h := hd.closure_eq
  rw [hc.closure_eq] at h
  rw [h]
  trivial
