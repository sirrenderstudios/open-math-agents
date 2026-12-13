-- Upstream: statements/mo-264483.lean (declaration OMA.S_mo_264483.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_264483
import Mathlib

open OMA.S_mo_264483

theorem OMA.solution : type_of% @OMA.S_mo_264483.main := by
  intro R _
  have h1 : ∀ (A : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R),
      areaForm (A.mulVec v) (A.mulVec w) = A.det * areaForm v w := by
    intro A v w
    simp only [areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro A
    constructor
    · intro h
      have h2 := h ![1, 0] ![0, 1]
      rw [h1] at h2
      simpa [areaForm] using h2
    · intro h v w
      rw [h1, h, one_mul]
  · intro A v w
    rw [h1, A.2, one_mul]
