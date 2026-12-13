-- Upstream: statements/mo-331556.lean (declaration OMA.S_mo_331556.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_331556
import Mathlib

open OMA.S_mo_331556

theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B hAB
  refine ⟨fun x => by simp, fun t x => ?_, fun s t x => ?_⟩
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    have h2 := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t h
    simpa [Function.comp_def] using h2
  · have hc : Commute (t • A) (s • B) := ((show Commute A B from hAB).smul_left t).smul_right s
    have := congrArg (fun L : E →L[ℝ] E => L x) hc.exp.eq
    simpa using this
