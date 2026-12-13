import OMAStatements.S_mo_351910
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  refine ⟨fun G A _ _ c ω hc hω => ⟨fun g hg => ?_, fun g => ?_⟩,
    ⟨ℤˣ, inferInstance, MonoidHom.id _, MonoidHom.id _, fun g => rfl,
      fun g => (Int.units_inv_eq_self g).symm, -1, rfl, by decide⟩⟩
  · have h := hω g
    rw [hg] at h
    calc ω g ^ 2 = ω g * ω g := pow_two _
      _ = ω g * (ω g)⁻¹ := congrArg (fun z => ω g * z) h
      _ = 1 := mul_inv_cancel _
  · rw [map_mul, hω, mul_inv_cancel]
