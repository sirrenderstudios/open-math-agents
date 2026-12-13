-- Upstream: statements/mo-227807.lean (declaration OMA.S_mo_227807.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_227807
import Mathlib

open OMA.S_mo_227807

theorem OMA.solution : type_of% @OMA.S_mo_227807.main := by
  intro R M _ _ _ A hA
  constructor
  · intro hmax x
    refine ⟨fun hx => ?_, fun hx a ha => (hA a ha x hx)⟩
    have hcomm : ∀ u ∈ insert x (A : Set M), ∀ v ∈ insert x (A : Set M), u * v = v * u := by
      intro u hu v hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · rfl
      · exact (hx v hv).symm
      · exact hx u hu
      · exact hA u hu v hv
    have hle := Algebra.adjoin_le_centralizer_centralizer R (insert x (A : Set M))
    have hB : ∀ p ∈ Algebra.adjoin R (insert x (A : Set M)), ∀ q ∈ Algebra.adjoin R (insert x (A : Set M)), p * q = q * p :=
      fun p hp q hq => Set.centralizer_centralizer_comm_of_comm hcomm p (hle hp) q (hle hq)
    have hAB : A ≤ Algebra.adjoin R (insert x (A : Set M)) :=
      fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
    have := hmax _ hB hAB
    rw [← this]
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · intro h B hB hAB
    exact le_antisymm (fun x hx => (h x).mp (fun a ha => hB a (hAB ha) x hx)) hAB
