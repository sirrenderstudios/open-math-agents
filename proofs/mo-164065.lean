import OMAStatements.S_mo_164065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  intro A _ s hs hN
  rw [isNoetherianRing_iff, isNoetherian_def]
  intro I
  refine Ideal.fg_of_localizationSpan (s : Set A) hs (fun g => ?_)
  haveI := hN g.1 g.2
  exact IsNoetherian.noetherian _
