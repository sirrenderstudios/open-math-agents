import OMAStatements.S_mo_333764

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  rintro n (rfl | rfl)
  · refine ⟨9 * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, by norm_num; ring⟩
    have hcoeff : (9 * (X : ℤ[X]) ^ 4).coeff 4 ≠ 0 := by simp
    have hle : 4 ≤ (9 * (X : ℤ[X]) ^ 4).natDegree := le_natDegree_of_ne_zero hcoeff
    omega
  · refine ⟨1 + 6 * X ^ 3, 1 - 6 * X ^ 3, -6 * X ^ 2, ?_, by norm_num; ring⟩
    have hcoeff : (1 + 6 * (X : ℤ[X]) ^ 3).coeff 3 ≠ 0 := by simp [coeff_one]
    have hle : 3 ≤ (1 + 6 * (X : ℤ[X]) ^ 3).natDegree := le_natDegree_of_ne_zero hcoeff
    omega
