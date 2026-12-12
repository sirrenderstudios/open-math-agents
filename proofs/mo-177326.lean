-- Upstream: statements/mo-177326.lean (declaration OMA.S_mo_177326.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_177326
import Mathlib

open OMA.S_mo_177326

theorem OMA.solution : type_of% @OMA.S_mo_177326.main := by
  intro L _ D h
  rw [← Cardinal.mk_set]
  refine Cardinal.mk_le_of_injective (f := fun x : L => {d : D | (d : L) < x}) ?_
  intro x y hxy
  replace hxy : {d : D | (d : L) < x} = {d : D | (d : L) < y} := hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨d, hd, h1, h2⟩ := h x y hl
    have hm : (⟨d, hd⟩ : D) ∈ {d : D | (d : L) < y} := h2
    rw [← hxy] at hm
    exact absurd hm (not_lt.2 h1.le)
  · obtain ⟨d, hd, h1, h2⟩ := h y x hl
    have hm : (⟨d, hd⟩ : D) ∈ {d : D | (d : L) < x} := h2
    rw [hxy] at hm
    exact absurd hm (not_lt.2 h1.le)
