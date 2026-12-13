-- Upstream: statements/mo-356622.lean (declaration OMA.S_mo_356622.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_356622
import Mathlib

open OMA.S_mo_356622

theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨fun g ρ f => ?_, fun ρ₁ ρ₂ f => ?_, fun ρ f => ?_⟩
  · funext x
    simp only [heckeOp, OMA.S_mo_356622.trans, sub_add_eq_add_sub]
  · funext x
    simp only [heckeOp, conv, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => by simp [mul_assoc, add_assoc]).symm
  · have hshift : ∀ s : G, ‖WithLp.toLp 2 (fun x => f (x + s))‖ = ‖WithLp.toLp 2 f‖ := by
      intro s
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun x => rfl)
    have hdecomp : WithLp.toLp 2 (heckeOp ρ f) = ∑ s, ρ s • WithLp.toLp 2 (fun x => f (x + s)) := by
      ext x
      simp [heckeOp]
    rw [hdecomp]
    calc ‖∑ s, ρ s • WithLp.toLp 2 (fun x => f (x + s))‖ ≤ ∑ s, ‖ρ s • WithLp.toLp 2 (fun x => f (x + s))‖ := norm_sum_le _ _
      _ = ∑ s, ‖ρ s‖ * ‖WithLp.toLp 2 f‖ := by simp only [norm_smul, hshift]
      _ = _ := (Finset.sum_mul ..).symm
