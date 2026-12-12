-- Upstream: statements/mo-284277.lean (declaration OMA.S_mo_284277.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_284277
import Mathlib

open OMA.S_mo_284277

theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨fun n r u v => ⟨fun i => ?_, fun i j h => ?_⟩, fun n r hr u v h => ?_, fun n => ?_⟩
  · rw [norm_smul, Circle.norm_coe, one_mul, v.2.1 i]
  · dsimp only
    rw [inner_smul_left, inner_smul_right, v.2.2 h, mul_zero, mul_zero]
  · have h0 : (u : ℂ) • v.1 ⟨0, hr⟩ = v.1 ⟨0, hr⟩ := congrFun h ⟨0, hr⟩
    have hw : v.1 ⟨0, hr⟩ ≠ 0 := by
      intro h1
      have h2 := v.2.1 ⟨0, hr⟩
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    have h3 : ((u : ℂ) - 1) • v.1 ⟨0, hr⟩ = 0 := by rw [sub_smul, one_smul, h0, sub_self]
    exact Circle.ext (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hw))
  · let e : ComplexStiefel n 1 ≃ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      { toFun := fun v => ⟨v.1 0, mem_sphere_zero_iff_norm.2 (v.2.1 0)⟩
        invFun := fun x => ⟨fun _ => x.1,
          ⟨fun _ => mem_sphere_zero_iff_norm.1 x.2, fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩
        left_inv := fun v => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
        right_inv := fun _ => rfl }
    exact ⟨e, fun _ _ => rfl⟩
