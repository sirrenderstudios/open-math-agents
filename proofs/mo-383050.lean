-- Upstream: statements/mo-383050.lean (declaration OMA.S_mo_383050.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_383050
import Mathlib

open OMA.S_mo_383050

theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => funext fun p => ?_
    simp [blockPerm]
  · intro σ τ
    refine LinearMap.ext fun v => funext fun p => ?_
    simp [blockPerm]
  · intro σ
    have h : blockPerm σ
        = Matrix.toLin' (Equiv.Perm.permMatrix ℝ (Equiv.prodCongr σ⁻¹ (Equiv.refl (Fin 2)))) := by
      refine LinearMap.ext fun v => ?_
      rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
      rfl
    have hs : Equiv.Perm.sign (Equiv.prodCongr σ⁻¹ (Equiv.refl (Fin 2))) = 1 := by
      rw [Equiv.Perm.sign_eq_sign_of_equiv _ (Equiv.prodCongrRight fun _ : Fin 2 => σ⁻¹)
        (Equiv.prodComm _ _) (fun x => rfl), Equiv.Perm.sign_prodCongrRight]
      simp [Fin.prod_univ_two]
    rw [h, LinearMap.det_toLin', Matrix.det_permutation, hs]
    simp
