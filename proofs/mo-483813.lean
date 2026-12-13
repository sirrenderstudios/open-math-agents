import OMAStatements.S_mo_483813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483813.main := by
  intro p
  refine ⟨{ carrier := {g | p ∣ g.1 2 0 ∧ p ∣ g.1 2 1}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },
    fun g => Iff.rfl⟩
  · rintro a b ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
    exact ⟨dvd_add (dvd_add (a0.mul_right _) (a1.mul_right _)) (b0.mul_left _),
      dvd_add (dvd_add (a0.mul_right _) (a1.mul_right _)) (b1.mul_left _)⟩
  · simp
  · rintro a ⟨a0, a1⟩
    simp only [Set.mem_setOf_eq, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val]
    constructor
    · exact Dvd.dvd.mul_left (by
        simp [dvd_add, dvd_sub, Dvd.dvd.mul_left, Dvd.dvd.mul_right, a0, a1]) _
    · exact Dvd.dvd.mul_left (by
        simp [dvd_add, dvd_sub, Dvd.dvd.mul_left, Dvd.dvd.mul_right, a0, a1]) _
