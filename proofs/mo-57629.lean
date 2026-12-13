-- Upstream: statements/mo-57629.lean (declaration OMA.S_mo_57629.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_57629
import Mathlib

open OMA.S_mo_57629


theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ (g : Fin (m + 1) → ℝ) (i : Fin (m + 1)),
      ∑ σ : Equiv.Perm (Fin (m + 1)), g (σ i) = (m.factorial : ℝ) * ∑ j, g j := by
    intro g i
    have h1 : ∑ σ : Equiv.Perm (Fin (m + 1)), g (σ i) = ∑ τ : Equiv.Perm (Fin (m + 1)), g (τ 0) := by
      rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i 0)) (fun τ : Equiv.Perm (Fin (m + 1)) => g (τ 0))]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp [Equiv.Perm.mul_apply]
    rw [h1, ← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := m)).symm]
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.sum_prod_type, Finset.sum_const, Fintype.card_perm]
    rw [Finset.mul_sum]
  rw [Finset.sum_comm, Nat.add_sub_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => key (A i) i)
