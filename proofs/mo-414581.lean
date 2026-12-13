-- Upstream: statements/mo-414581.lean (declaration OMA.S_mo_414581.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_414581
import Mathlib

open OMA.S_mo_414581

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  have sep : ∀ a b : D, a ≠ b → ∃ g : C(D, ℝ), g a ≠ g b := by
    intro a b hab
    obtain ⟨g, hga, hgb, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
      isClosed_singleton (Set.disjoint_singleton.2 hab)
    exact ⟨g, by simp [hga (Set.mem_singleton a), hgb (Set.mem_singleton b)]⟩
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hne
  by_cases hx : x1 = x2
  · subst hx
    have hy : y1 ≠ y2 := fun h => hne (by rw [h])
    obtain ⟨g, hg⟩ := sep y1 y2 hy
    refine ⟨_, ⟨((1 : C(D, ℝ)).comp ContinuousMap.fst) * (g.comp ContinuousMap.snd),
      Algebra.subset_adjoin ⟨1, g, rfl⟩, rfl⟩, ?_⟩
    simpa using hg
  · obtain ⟨g, hg⟩ := sep x1 x2 hx
    refine ⟨_, ⟨(g.comp ContinuousMap.fst) * ((1 : C(D, ℝ)).comp ContinuousMap.snd),
      Algebra.subset_adjoin ⟨g, 1, rfl⟩, rfl⟩, ?_⟩
    simpa using hg
