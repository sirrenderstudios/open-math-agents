import OMAStatements.S_mo_253296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ P
  have hPA : P * G.adjMatrix R = (G.adjMatrix R).submatrix σ id :=
    PEquiv.toMatrix_toPEquiv_mul σ _
  have hAP : G.adjMatrix R * P = (G.adjMatrix R).submatrix id σ.symm :=
    PEquiv.mul_toMatrix_toPEquiv _ σ
  have hPt : P.transpose = (σ⁻¹).toPEquiv.toMatrix := Matrix.transpose_permMatrix σ
  constructor
  · rw [hPt, hPA, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [SimpleGraph.adjMatrix_apply, Equiv.Perm.inv_def]
  · rw [hPA, hAP]
    constructor
    · intro h u v
      have h' := congrFun (congrFun h u) (σ v)
      simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply,
        Equiv.symm_apply_apply] at h'
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj (σ u) (σ v) <;> simp_all
    · intro h
      ext u v
      have h' := h u (σ.symm v)
      rw [Equiv.apply_symm_apply] at h'
      simp [SimpleGraph.adjMatrix_apply, h']
