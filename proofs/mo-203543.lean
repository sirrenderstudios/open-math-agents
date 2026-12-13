import OMAStatements.S_mo_203543
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203543.main := by
  refine ⟨fun A _ _ u v hu hv huu hvv => ?_, fun A B _ _ I => ⟨fun g g' h => ?_, fun f => ?_⟩⟩
  · have h1 : (u * v) * (v * u) = 1 := by
      rw [mul_assoc, ← mul_assoc v v u, hvv, one_mul, huu]
    have h2 : (v * u) * (u * v) = 1 := by
      rw [mul_assoc, ← mul_assoc u u v, huu, one_mul, hvv]
    refine ⟨h1, h2, by rw [star_mul, hu, hv], fun n => ?_⟩
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, huu]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc]
  · apply Ideal.Quotient.ringHom_ext
    exact congrArg Subtype.val h
  · exact ⟨Ideal.Quotient.lift I f.1 f.2, Subtype.ext (Ideal.Quotient.lift_comp_mk I f.1 f.2)⟩
