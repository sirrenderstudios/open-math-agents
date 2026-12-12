-- Upstream: statements/mo-219695.lean (declaration OMA.S_mo_219695.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_219695
import Mathlib

open OMA.S_mo_219695

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  refine ⟨fun Z Y _ _ _ _ _ B => ?_, fun X Z Y _ _ _ _ _ _ _ T A B hT => ?_⟩
  · have hK : IsCompact (B '' Metric.closedBall (0 : Z) 1) :=
      (isCompact_closedBall (0 : Z) 1).image B.continuous
    exact ⟨hK, by rw [hK.isClosed.closure_eq]; exact hK⟩
  · subst hT
    have hK : IsCompact (B '' Metric.closedBall (0 : Z) ‖A‖) :=
      (isCompact_closedBall (0 : Z) ‖A‖).image B.continuous
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨A x, mem_closedBall_zero_iff.2 ((A.le_opNorm x).trans ?_), rfl⟩
    exact mul_le_of_le_one_right (norm_nonneg A) (mem_closedBall_zero_iff.1 hx)
