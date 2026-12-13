import OMAStatements.S_mo_339031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G _
  have hc : ∀ x y : G, OMA.S_mo_339031.conjOp x y = x * y * x⁻¹ := fun _ _ => rfl
  refine ⟨fun x => by simp [hc], fun x => ?_, fun x y z => by simp only [hc]; group, ?_, fun t => ?_⟩
  · refine ⟨fun a b h => ?_, fun y => ⟨x⁻¹ * y * x, by simp only [hc]; group⟩⟩
    simp only [hc] at h
    exact mul_left_cancel (mul_right_cancel h)
  · constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [OMA.S_mo_339031.braidMap, hc, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 := mul_left_cancel (mul_right_cancel h1)
      rw [h2]
    · rintro ⟨a, b⟩
      refine ⟨(b, b⁻¹ * a * b), ?_⟩
      refine Prod.ext ?_ ?_ <;> simp only [OMA.S_mo_339031.braidMap, hc] <;> group
  · obtain ⟨a, b, c⟩ := t
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [OMA.S_mo_339031.sigma1, OMA.S_mo_339031.sigma2, OMA.S_mo_339031.braidMap, hc] <;>
      group
