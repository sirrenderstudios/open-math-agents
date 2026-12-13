-- Upstream: statements/mo-479388.lean (declaration OMA.S_mo_479388.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_479388
import Mathlib

open OMA.S_mo_479388

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  refine ⟨?_, ?_⟩
  · intro Ωs αs βs Ω α β dα dβ hα hβ hdα hdβ
    refine ⟨fun c => ?_, ?_, fun c => ?_⟩
    · exact ((hdα.const_mul c).add hdβ).congr (fun s => by ring)
    · exact ((hdβ.const_mul α).add (hdα.mul hβ)).congr (fun s => by ring)
    · simp
  · intro αs h
    have : CauchySeq αs := cauchySeq_of_summable_dist (by simpa [Real.dist_eq] using h)
    exact cauchySeq_tendsto_of_complete this
