-- Upstream: statements/mo-487134.lean (declaration OMA.S_mo_487134.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_487134
import Mathlib

open OMA.S_mo_487134

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  refine ⟨fun p τ => ?_, fun σ => ?_⟩
  · rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
      simp [MvPolynomial.rename_rename, Equiv.Perm.coe_mul]
  · show MvPolynomial.rename σ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℤ)
    have hV : (Matrix.vandermonde fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).det =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℤ) :=
      Matrix.det_vandermonde _
    have hM : (MvPolynomial.rename σ).mapMatrix
        (Matrix.vandermonde fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) =
        (Matrix.vandermonde fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [← hV, AlgHom.map_det, hM, Matrix.det_permute]
