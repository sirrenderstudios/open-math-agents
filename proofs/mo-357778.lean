import OMAStatements.S_mo_357778

-- Upstream: statements/mo-357778.lean (declaration OMA.S_mo_357778.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_357778 in
open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357778.main) := by
  intro h
  have key : ∀ (M : Type) [TopologicalSpace M] [DiscreteTopology M] (f : M → ℝ),
      Function.Surjective f → False := by
    intro M _ _ f hf
    let _ : ChartedSpace (Fin 0 → ℝ) M := ChartedSpace.ofDiscreteTopology
    have _ : IsManifold (𝓘(ℝ, Fin 0 → ℝ)) ∞ M := IsManifold.of_discreteTopology _
    have hr := h M f contMDiff_of_discreteTopology
    have hs : {y : ℝ | ∀ x : M, f x = y →
        Function.Surjective (mfderiv (𝓘(ℝ, Fin 0 → ℝ)) (𝓘(ℝ, ℝ)) f x)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      obtain ⟨x, rfl⟩ := hf y
      obtain ⟨v, hv⟩ := hy x rfl (1 : ℝ)
      have hv0 : v = 0 := Subsingleton.elim (α := Fin 0 → ℝ) v 0
      rw [hv0, map_zero] at hv
      exact zero_ne_one (α := ℝ) hv
    rw [hs] at hr
    exact Set.not_nonempty_empty (dense_of_mem_residual hr).nonempty
  exact @key ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) id Function.surjective_id
