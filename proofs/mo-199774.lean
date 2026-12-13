-- Upstream: statements/mo-199774.lean (declaration OMA.S_mo_199774.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_199774
import Mathlib

open OMA.S_mo_199774

theorem OMA.solution : type_of% @OMA.S_mo_199774.main := by
  intro R V _ _ _ N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply PiTensorProduct.ext
    ext x
    simp [diagAction, PiTensorProduct.map_tprod]
  · intro g₁ g₂
    apply PiTensorProduct.ext
    ext x
    simp [diagAction, PiTensorProduct.map_tprod]
  · apply PiTensorProduct.ext
    ext x
    simp [permAction, PiTensorProduct.reindex_tprod]
    rfl
  · intro σ τ
    apply PiTensorProduct.ext
    ext x
    simp [permAction, PiTensorProduct.reindex_tprod]
    rfl
  · intro g σ
    apply PiTensorProduct.ext
    ext x
    simp [diagAction, permAction, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
