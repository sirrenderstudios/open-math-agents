import OMAStatements.S_mo_499183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499183.main := by
  intro R _ r s
  let f : Matrix (Fin r) (Fin r) R × Matrix (Fin s) (Fin s) R →*
      Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) R :=
    { toFun := fun p => Matrix.fromBlocks p.1 0 0 p.2, map_one' := by simp [Matrix.fromBlocks_one], map_mul' := by intro p q; simp [Matrix.fromBlocks_multiply] }
  refine ⟨(Units.map f).comp (MulEquiv.prodUnits.symm.toMonoidHom), ?_, fun A B => rfl,
    fun A B => ?_⟩
  · rintro ⟨A, B⟩ ⟨A', B'⟩ h
    have h' := congrArg Units.val h
    have h2 : Matrix.fromBlocks A.val 0 0 B.val = Matrix.fromBlocks A'.val 0 0 B'.val := h'
    rw [Matrix.fromBlocks_inj] at h2
    exact Prod.ext (Units.ext h2.1) (Units.ext h2.2.2.2)
  · show (Matrix.fromBlocks A.val 0 0 B.val).det = _
    rw [Matrix.det_fromBlocks_zero₂₁]
