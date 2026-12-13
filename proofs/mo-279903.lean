import OMAStatements.S_mo_279903
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ Ric hc hpos
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty (x := (0 : E))).2 zero_le_one) hc.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  have key : ∀ v : E, Ric u u * ‖v‖ ^ 2 ≤ Ric v v := by
    intro v
    by_cases hv : v = 0
    · rw [hv]; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
      have h1 : Ric u u ≤ Ric (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hw
      have e : Ric (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = Ric v v / ‖v‖ ^ 2 := by
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [e, le_div_iff₀ (by positivity)] at h1
      exact h1
  refine ⟨Ric u u, hpos u hu0, key, fun G dL h g v => ?_⟩
  rw [← h g v]
  exact key _
