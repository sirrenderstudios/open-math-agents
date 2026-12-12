-- Upstream: statements/mo-23793.lean (declaration OMA.S_mo_23793.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_23793
import Mathlib

open OMA.S_mo_23793

theorem OMA.solution : type_of% @OMA.S_mo_23793.main := by
  intro X _ D
  have hD : ∀ (x : X) (n : ℤ), D (iterZ D n x) ∈ orbit D x ∧ D.symm (iterZ D n x) ∈ orbit D x := by
    intro x n
    rcases n with k | k
    · refine ⟨⟨Int.ofNat (k + 1), ?_⟩, ?_⟩
      · simp only [iterZ]
        rw [Function.iterate_succ_apply']
      · rcases k with _ | k
        · exact ⟨Int.negSucc 0, by simp [iterZ]⟩
        · refine ⟨Int.ofNat k, ?_⟩
          simp only [iterZ]
          rw [Function.iterate_succ_apply' _ k, Homeomorph.symm_apply_apply]
    · refine ⟨?_, ⟨Int.negSucc (k + 1), ?_⟩⟩
      · rcases k with _ | k
        · exact ⟨Int.ofNat 0, by simp [iterZ]⟩
        · refine ⟨Int.negSucc k, ?_⟩
          simp only [iterZ]
          rw [Function.iterate_succ_apply' _ (k + 1), Homeomorph.apply_symm_apply]
      · simp only [iterZ]
        rw [Function.iterate_succ_apply' _ (k + 1)]
  have h0mem : ∀ x : X, x ∈ orbit D x := fun x => ⟨0, rfl⟩
  have hcl : ∀ x, D '' closure (orbit D x) = closure (orbit D x) := by
    intro x
    rw [D.image_closure]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hD x n).1
    · rintro _ ⟨n, rfl⟩
      exact ⟨_, (hD x n).2, D.apply_symm_apply _⟩
  refine ⟨⟨fun h x => ?_, fun h F hF hDF => ?_⟩, ?_⟩
  · rcases h _ isClosed_closure (hcl x) with h0 | h1
    · have hx : x ∈ closure (orbit D x) := subset_closure (h0mem x)
      rw [h0] at hx
      simp at hx
    · exact dense_iff_closure_eq.mpr h1
  · rcases F.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact Or.inl h0
    · right
      have hf : ∀ y ∈ F, D y ∈ F := fun y hy => by
        rw [← hDF]
        exact Set.mem_image_of_mem D hy
      have hb : ∀ y ∈ F, D.symm y ∈ F := fun y hy => by
        rw [← hDF] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa using hz
      have hit : ∀ g : X → X, (∀ y ∈ F, g y ∈ F) → ∀ k : ℕ, g^[k] x ∈ F := by
        intro g hg k
        induction k with
        | zero => exact hx
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hg _ ih
      have hsub : orbit D x ⊆ F := by
        rintro _ ⟨n, rfl⟩
        rcases n with k | k
        · exact hit D hf k
        · exact hit D.symm hb (k + 1)
      have hc := closure_minimal hsub hF
      rw [(h x).closure_eq] at hc
      exact Set.eq_univ_of_univ_subset hc
  · intro hmin Y _ _ f hf hinv x y
    have hFc : IsClosed (f ⁻¹' {f x}) := isClosed_singleton.preimage hf
    have hDF : D '' (f ⁻¹' {f x}) = f ⁻¹' {f x} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
        rw [hinv]
        exact hw
      · intro hz
        refine ⟨D.symm z, ?_, D.apply_symm_apply z⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
        rw [← hz, ← hinv (D.symm z), D.apply_symm_apply]
    rcases hmin _ hFc hDF with h0 | h1
    · have hx : x ∈ f ⁻¹' {f x} := by simp
      rw [h0] at hx
      simp at hx
    · have hy : y ∈ f ⁻¹' {f x} := by
        rw [h1]
        exact Set.mem_univ y
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
      exact hy.symm
