-- Upstream: statements/mo-188685.lean (declaration OMA.S_mo_188685.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_188685
import Mathlib

open OMA.S_mo_188685

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R _
  have hX : ∀ (M : Matrix (Fin 2) (Fin 2) R) (i : Fin 2), matSubst M (MvPolynomial.X i) =
      MvPolynomial.C (M i 0) * MvPolynomial.X 0 + MvPolynomial.C (M i 1) * MvPolynomial.X 1 := by
    intro M i; fin_cases i <;> simp [matSubst]
  refine ⟨fun M d P hP => ?_, fun P => ?_, fun M₁ M₂ P => ?_⟩
  · have hg : ∀ i, ((![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 0 1) * MvPolynomial.X 1,
        MvPolynomial.C (M 1 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) R) i).IsHomogeneous 1 := by
      intro i
      fin_cases i <;> exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    have := hP.eval₂ (algebraMap R (MvPolynomial (Fin 2) R)) _ (fun r => MvPolynomial.isHomogeneous_C _ r) hg
    rw [one_mul] at this
    exact this
  · have : matSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext; intro i; rw [hX]; fin_cases i <;> simp [Matrix.one_fin_two]
    rw [this]; rfl
  · have : matSubst (M₁ * M₂) = (matSubst M₂).comp (matSubst M₁) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, hX, map_add, map_mul, MvPolynomial.algHom_C, Matrix.mul_apply,
        Fin.sum_univ_two, MvPolynomial.C_add, MvPolynomial.C_mul, MvPolynomial.algebraMap_eq]
      ring
    rw [this]; rfl
