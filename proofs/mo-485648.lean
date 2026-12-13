-- Upstream: statements/mo-485648.lean (declaration OMA.S_mo_485648.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_485648
import Mathlib

open OMA.S_mo_485648

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  refine ⟨fun P _ C A hC hA x hx y hy => ?_, fun P _ k C hC hcov A hA => ?_⟩
  · by_contra hne
    rcases hC hx.1 hy.1 hne with h | h
    · exact hA hx.2 hy.2 hne h
    · exact hA hy.2 hx.2 (Ne.symm hne) h
  · choose g hg using hcov
    have hinj : Set.InjOn g A := by
      intro x hx y hy hxy
      by_contra hne
      have hy' : y ∈ C (g x) := by rw [hxy]; exact hg y
      rcases hC (g x) (hg x) hy' hne with h | h
      · exact hA hx hy hne h
      · exact hA hy hx (Ne.symm hne) h
    calc A.card = (A.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
