-- Upstream: statements/mo-499519.lean (declaration OMA.S_mo_499519.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_499519
import Mathlib

open OMA.S_mo_499519
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_499519.main := by
  intro C D _ _ X Y e i p hi hp F
  subst hp
  have hie : i ≫ (p ≫ i) = i := by rw [← Category.assoc, hi, Category.id_comp]
  have hep : (p ≫ i) ≫ p = p := by rw [Category.assoc, hi, Category.comp_id]
  refine ⟨⟨{ lift := fun s => s.π.app WalkingParallelPair.zero ≫ F.map p, fac := ?_, uniq := ?_ }⟩,
    ⟨{ desc := fun s => F.map i ≫ s.ι.app WalkingParallelPair.one, fac := ?_, uniq := ?_ }⟩⟩
  · intro s j
    have h1 := s.w WalkingParallelPairHom.left
    have h2 := s.w WalkingParallelPairHom.right
    simp at h1 h2
    cases j
    · simp only [Functor.mapCone_π_app, Fork.ofι_π_app, Category.assoc, ← Functor.map_comp]
      try simp only [Functor.map_comp, Category.assoc] at h1 h2 ⊢
      exact h1.trans h2.symm
    · simp only [Functor.mapCone_π_app, Fork.ofι_π_app, Category.assoc, hie]
      try simp only [Functor.map_comp, Category.assoc] at h1 h2 ⊢
      exact h1
  · intro s m hm
    have h0 := hm WalkingParallelPair.zero
    simp at h0
    rw [← h0]
    simp [← F.map_comp, hi]
  · intro s j
    have h1 := s.w WalkingParallelPairHom.left
    have h2 := s.w WalkingParallelPairHom.right
    simp at h1 h2
    cases j
    · simp only [Functor.mapCocone_ι_app, Cofork.ofπ_ι_app, hep]
      try simp only [Functor.map_comp, Category.assoc] at h1 h2 ⊢
      exact h1
    · simp only [Functor.mapCocone_ι_app, Cofork.ofπ_ι_app]
      try simp only [Functor.map_comp, Category.assoc] at h1 h2 ⊢
      exact h1.trans h2.symm
  · intro s m hm
    have h1 := hm WalkingParallelPair.one
    simp at h1
    rw [← h1]
    simp [← F.map_comp_assoc, hi]
