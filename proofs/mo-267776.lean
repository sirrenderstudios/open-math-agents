-- Upstream: statements/mo-267776.lean (declaration OMA.S_mo_267776.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_267776
import Mathlib

open OMA.S_mo_267776

theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  have hspan : ∀ (g : G), ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F := by
    intro g p hp
    induction hp using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span (hF g x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  have hinv : ∀ (p : R) (g : G), ρ g (reynolds ρ p) = reynolds ρ p := by
    intro p g
    simp only [reynolds, map_smul, map_sum, ← AlgEquiv.mul_apply, ← map_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hfix : ∀ p : R, (∀ g : G, ρ g p = p) → reynolds ρ p = p := by
    intro p hp
    simp only [reynolds, hp, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  refine ⟨hspan, hinv, hfix, fun p => hfix _ (hinv p), fun p hp => ?_⟩
  rw [reynolds, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun g _ => hspan g p hp)
