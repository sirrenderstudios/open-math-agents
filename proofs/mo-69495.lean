-- Upstream: statements/mo-69495.lean (declaration OMA.S_mo_69495.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_69495
import Mathlib

open Matrix MeasureTheory ProbabilityTheory
open OMA.S_mo_69495

theorem OMA.solution : type_of% @OMA.S_mo_69495.main := by
  intro p k hp hk Ω _ μ _ B d hd
  refine ⟨fun ω => ?_, fun i => ?_⟩
  · have h1 := Matrix.posSemidef_self_mul_conjTranspose (B ω)
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.posDef_diagonal_iff.mpr (hd ω))
  · intro X Y S hX hY hXY
    have hS : S = X + Y := by
      funext ω
      simp [S, X, Y, factorDraw]
    rw [hS]
    exact ⟨integral_add (hX.integrable one_le_two) (hY.integrable one_le_two),
      hXY.variance_add hX hY⟩
