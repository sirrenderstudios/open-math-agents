-- Upstream: statements/mo-384481.lean (declaration OMA.S_mo_384481.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_384481
import Mathlib

open OMA.S_mo_384481

namespace OMA.H384481
open Polynomial LaurentPolynomial

lemma coeff0 {k : Type} [Field k] (f : Polynomial k) :
    (Polynomial.toLaurent f).coeff 0 = f.coeff 0 := by
  have := Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective f.toFinsupp.coeff 0
  rw [coeff_toLaurent]
  exact this

end OMA.H384481

open Polynomial LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  rintro k _ n _ A B R _ _ _ C ⟨a, b, hab⟩
  have h1 := congrArg (fun r => C.mR r * C.U) hab
  simp only [map_add, add_mul, map_one, one_mul] at h1
  rw [C.glueRight, C.glueLeft, map_mul C.mA, C.coordA, map_mul C.mB, C.coordB] at h1
  set M := Polynomial.toLaurent.mapMatrix ((X : Polynomial k) • (1 : Matrix (Fin n) (Fin n) _) * C.mA a)
  set N := (atInfinity k).mapMatrix ((X : Polynomial k) • (1 : Matrix (Fin n) (Fin n) _) * C.mB b)
  have h2 : C.U * N = (1 - M) * C.U := by
    rw [sub_mul, one_mul]; exact eq_sub_of_add_eq' h1
  have hdet := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hU : IsUnit C.U.det := Matrix.isUnit_det_of_right_inverse C.inv
  have hNM : N.det = (1 - M).det := by
    rw [mul_comm (1 - M).det] at hdet
    exact hU.mul_left_cancel hdet
  have e1 : N.det = atInfinity k (Matrix.det ((X : Polynomial k) • (1 : Matrix (Fin n) (Fin n) _) * C.mB b)) :=
    (RingHom.map_det _ _).symm
  have e2 : (1 - M).det = Polynomial.toLaurent (Matrix.det (1 - (X : Polynomial k) • (1 : Matrix (Fin n) (Fin n) _) * C.mA a)) := by
    rw [RingHom.map_det, map_sub, map_one]
  have hc := congrArg (fun f : LaurentPolynomial k => f.coeff 0) hNM
  simp only [e1, e2, atInfinity, RingHom.comp_apply, OMA.H384481.coeff0] at hc
  change (invert (Polynomial.toLaurent _)).coeff 0 = _ at hc
  rw [invert_apply, neg_zero, OMA.H384481.coeff0, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    RingHom.map_det, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_sub, map_one] at hc
  have z : ∀ P : Matrix (Fin n) (Fin n) (Polynomial k),
      (Polynomial.evalRingHom (0 : k)).mapMatrix ((X : Polynomial k) • P) = 0 := by
    intro P; ext i j; simp
  rw [z, z, sub_zero, Matrix.det_one, Matrix.det_zero] at hc
  exact zero_ne_one hc
