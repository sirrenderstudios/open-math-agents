-- Upstream: statements/mo-489771.lean (declaration OMA.S_mo_489771.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489771
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_489771.main := by
  intro R A B _ _ _ lA rA lB rB t
  letI : Algebra R A := rA.toAlgebra
  letI : Algebra R B := lB.toAlgebra
  intro u v u' v'
  have hv : ((u⁻¹ * v : Aˣ) : A) = (t : R) • ((u⁻¹ : Aˣ) : A) := by
    rw [Algebra.smul_def, Units.val_mul, mul_comm]
    rfl
  have hu : (t : R) • ((u'⁻¹ * v' : Bˣ) : B) = (v' : B) := by
    rw [Algebra.smul_def, Units.val_mul, ← mul_assoc]
    have h1 : algebraMap R B (t : R) = (u' : B) := rfl
    rw [h1, Units.mul_inv, one_mul]
  rw [hv, TensorProduct.smul_tmul, hu]
