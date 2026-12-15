import OMAStatements.S_mo_22949
import Mathlib

open Matrix OMA.S_mo_22949

theorem OMA.solution : type_of% @OMA.S_mo_22949.main := by
  intro k _
  have key : ∀ (g : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k),
      Ad g X = X ↔ (g : Matrix (Fin 2) (Fin 2) k) * X = X * g := by
    intro g X
    simp only [Ad]
    constructor
    · intro h
      calc (g : Matrix (Fin 2) (Fin 2) k) * X
          = (g : Matrix (Fin 2) (Fin 2) k) * X *
              (((g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * g) := by
            rw [Units.inv_mul, Matrix.mul_one]
        _ = ((g : Matrix (Fin 2) (Fin 2) k) * X *
              ((g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) * g := by
            simp only [Matrix.mul_assoc]
        _ = X * g := by rw [h]
    · intro h
      rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hdet : ∀ g : GL (Fin 2) k, (g : Matrix (Fin 2) (Fin 2) k).det *
      ((g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = 1 := by
    intro g; rw [← det_mul, Units.mul_inv, det_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g X hX
    simp only [sl2, LinearMap.mem_ker, traceLinearMap_apply] at hX ⊢
    constructor
    · simp only [Ad]
      rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      exact hX
    · simp only [Ad, det_mul]
      linear_combination X.det * hdet g
  · intro g h X
    simp only [Ad, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
  · intro g c X Y
    simp only [Ad, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · intro g
    have toScalar : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 → (g : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 →
        (g : Matrix (Fin 2) (Fin 2) k) 0 0 = (g : Matrix (Fin 2) (Fin 2) k) 1 1 →
        ∀ Y : Matrix (Fin 2) (Fin 2) k, (g : Matrix (Fin 2) (Fin 2) k) * Y = Y * g := by
      intro h1 h2 h3 Y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, mul_comm]
    constructor
    · intro h
      have e1 := (key g _).1 (h !![0, 1; 0, 0] (by simp [sl2, Matrix.trace_fin_two]))
      have e2 := (key g _).1 (h !![0, 0; 1, 0] (by simp [sl2, Matrix.trace_fin_two]))
      have a1 := congrFun (congrFun e1 1) 1
      have a2 := congrFun (congrFun e1 0) 1
      have a3 := congrFun (congrFun e2 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
      have comm := toScalar (by first | linear_combination a1 | linear_combination -a1)
        (by first | linear_combination a3 | linear_combination -a3)
        (by first | linear_combination a2 | linear_combination -a2)
      rw [Subgroup.mem_center_iff]
      intro x
      apply Units.ext
      simp only [Units.val_mul]
      exact (comm x).symm
    · intro hc X _
      rw [key]
      let u : GL (Fin 2) k := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
        by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
        by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
      let v : GL (Fin 2) k := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
        by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
        by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
      have hu := congrArg Units.val (Subgroup.mem_center_iff.1 hc u)
      have hv := congrArg Units.val (Subgroup.mem_center_iff.1 hc v)
      simp only [Units.val_mul] at hu hv
      have a1 := congrFun (congrFun hu 1) 1
      have a2 := congrFun (congrFun hu 0) 1
      have a3 := congrFun (congrFun hv 0) 0
      simp [u, v, Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
      exact toScalar (by first | linear_combination a1 | linear_combination -a1)
        (by first | linear_combination a3 | linear_combination -a3)
        (by first | linear_combination a2 | linear_combination -a2) X
