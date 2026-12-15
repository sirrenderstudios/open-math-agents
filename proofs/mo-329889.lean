import OMAStatements.S_mo_329889
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj hR
  constructor
  · intro hG M
    have hη : ∀ Y : D, IsIso (adj.unit.app (G.obj Y)) := by
      intro Y
      have t := adj.right_triangle_components Y
      haveI : IsIso (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) := by
        rw [t]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
      exact IsIso.of_isIso_comp_right (adj.unit.app (G.obj Y)) (G.map (adj.counit.app Y))
    let i := G.objObjPreimageIso M
    have nat := adj.unit.naturality i.hom
    have e : adj.unit.app M = i.inv ≫ adj.unit.app (G.obj (G.objPreimage M)) ≫ (F ⋙ G).map i.hom := by
      rw [← nat]; simp
    rw [e]
    haveI := hη (G.objPreimage M)
    infer_instance
  · intro hU
    have hε : ∀ Y, IsIso (adj.counit.app Y) := by
      intro Y
      have t := adj.right_triangle_components Y
      haveI := hU (G.obj Y)
      haveI : IsIso (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) := by
        rw [t]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
      haveI : IsIso (G.map (adj.counit.app Y)) :=
        IsIso.of_isIso_comp_left (adj.unit.app (G.obj Y)) (G.map (adj.counit.app Y))
      exact isIso_of_reflects_iso _ G
    haveI : IsIso adj.unit := NatIso.isIso_of_isIso_app _
    haveI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
    exact (adj.toEquivalence).isEquivalence_inverse
