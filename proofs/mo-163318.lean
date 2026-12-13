import OMAStatements.S_mo_163318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ _ h hs
  haveI := hs
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN, hfin, hgN⟩ := h g hg
  rcases hN.eq_bot_or_eq_top with rfl | rfl
  · haveI := hfin
    haveI : Finite G := Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv
    exact not_finite G
  · exact hgN (Subgroup.mem_top g)
