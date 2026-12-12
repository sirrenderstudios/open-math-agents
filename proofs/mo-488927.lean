-- Upstream: statements/mo-488927.lean (declaration OMA.S_mo_488927.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_488927
import Mathlib

namespace OMA.P488927

theorem main_proof :
    ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ →
        (Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂) ∧
        ((Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
          dist c₁ c₂ ≤ r₁ + r₂) ∧
        (Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) →
          ((Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
            dist c₁ c₂ = r₁ + r₂)) := by
  intro c₁ c₂ r₁ r₂ h₁ h₂
  have e1 := disjoint_ball_ball_iff (x := c₁) (y := c₂) h₁ h₂
  have e2 : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
      dist c₁ c₂ ≤ r₁ + r₂ := by
    rw [← Set.not_disjoint_iff_nonempty_inter,
      disjoint_closedBall_closedBall_iff h₁.le h₂.le, not_lt]
  refine ⟨e1, e2, fun h => ?_⟩
  rw [e2]
  exact ⟨fun h' => le_antisymm h' (e1.1 h), fun h' => h'.le⟩

end OMA.P488927

theorem OMA.solution : type_of% @OMA.S_mo_488927.main := OMA.P488927.main_proof
