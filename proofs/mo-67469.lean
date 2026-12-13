-- Upstream: statements/mo-67469.lean (declaration OMA.S_mo_67469.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_67469
import Mathlib

open OMA.S_mo_67469

theorem OMA.solution : type_of% @OMA.S_mo_67469.main := by
  intro G _ S
  have h1 : Subgroup.centralizer (Subgroup.closure S : Set G) = Subgroup.centralizer S := by
    apply le_antisymm
    · exact Subgroup.centralizer_le Subgroup.subset_closure
    · intro g hg
      rw [Subgroup.mem_centralizer_iff] at hg ⊢
      intro y hy
      have hle : Subgroup.closure S ≤ Subgroup.centralizer ({g} : Set G) := by
        rw [Subgroup.closure_le]
        intro x hx
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro k hk
        rw [Set.mem_singleton_iff] at hk
        subst hk
        exact (hg x hx).symm
      have h2 := hle hy
      rw [Subgroup.mem_centralizer_iff] at h2
      exact (h2 g rfl).symm
  refine ⟨h1, ?_⟩
  rw [h1]
  ext g
  simp [Subgroup.mem_centralizer_iff, Subgroup.mem_iInf]
