-- Upstream: statements/mo-335510.lean (declaration OMA.S_mo_335510.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_335510
import Mathlib

open OMA.S_mo_335510

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_335510.main := by
  intro C D _ _ L
  have key : ∀ {X Y Z W : D} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W),
      IsIso (a ≫ b) → IsIso (b ≫ c) → IsIso b := by
    intro X Y Z W a b c h1 h2
    have e1 : b ≫ (c ≫ inv (b ≫ c)) = 𝟙 _ := by
      rw [← Category.assoc]; exact IsIso.hom_inv_id (b ≫ c)
    have e2 : (inv (a ≫ b) ≫ a) ≫ b = 𝟙 _ := by
      rw [Category.assoc]; exact IsIso.inv_hom_id (a ≫ b)
    refine ⟨⟨c ≫ inv (b ≫ c), e1, ?_⟩⟩
    calc (c ≫ inv (b ≫ c)) ≫ b
        = ((inv (a ≫ b) ≫ a) ≫ b) ≫ (c ≫ inv (b ≫ c)) ≫ b := by rw [e2, Category.id_comp]
      _ = (inv (a ≫ b) ≫ a) ≫ (b ≫ (c ≫ inv (b ≫ c))) ≫ b := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [e1, Category.id_comp]; exact e2
  refine ⟨fun f hf => ?_, fun f g hf hg => ?_, fun f g h hf => ?_, fun f g h hg => ?_, fun f g h h1 h2 => ?_⟩
  · haveI := hf; infer_instance
  · rw [L.map_comp]; haveI := hf; haveI := hg; infer_instance
  · rw [L.map_comp] at h; haveI := h; haveI := hf; exact IsIso.of_isIso_comp_left (L.map f) (L.map g)
  · rw [L.map_comp] at h; haveI := h; haveI := hg; exact IsIso.of_isIso_comp_right (L.map f) (L.map g)
  · rw [L.map_comp] at h1 h2
    have hg := key _ _ _ h1 h2
    haveI := h1; haveI := h2; haveI := hg
    have hf : IsIso (L.map f) := IsIso.of_isIso_comp_right (L.map f) (L.map g)
    have hh : IsIso (L.map h) := IsIso.of_isIso_comp_left (L.map g) (L.map h)
    refine ⟨hf, hg, hh, ?_⟩
    rw [L.map_comp, L.map_comp]; infer_instance
