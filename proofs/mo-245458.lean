import OMAStatements.S_mo_245458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245458.main := by
  refine ⟨fun M _ K hK hne x _ => hK.exists_infDist_eq_dist hne x, ?_⟩
  have hK : Metric.infDist (0 : ℝ) ({-1, 1} : Set ℝ) = 1 := by
    apply le_antisymm
    · have := Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) (s := ({-1, 1} : Set ℝ)) (y := 1) (by simp)
      simpa using this
    · rw [Metric.le_infDist ⟨1, by simp⟩]
      intro y hy
      rcases hy with rfl | rfl <;> simp [Real.dist_eq]
  refine ⟨{-1, 1}, 0, (Set.toFinite _).isCompact, ⟨1, by simp⟩, by simp, -1, by simp, 1, by simp,
    by norm_num, ?_, ?_⟩
  · rw [hK]; simp [Real.dist_eq]
  · rw [hK]; simp [Real.dist_eq]
