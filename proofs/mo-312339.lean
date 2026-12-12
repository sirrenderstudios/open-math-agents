-- Upstream: statements/mo-312339.lean (declaration OMA.S_mo_312339.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_312339
import Mathlib

open OMA.S_mo_312339

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hσσ hσd hd hc hdc hdd
  refine ⟨fun a b => ?_, fun b => ?_, fun α hα => ?_⟩
  · simp only [hd, map_add, hσd, hσσ, hdd]
    noncomm_ring
  · simp only [map_sub, hd, hdc, hc]
    noncomm_ring
  · intro d' c'
    refine ⟨fun x => ?_, fun a b => ?_, ?_, ?_, fun b => ?_⟩ <;>
      simp only [d', c', map_add, map_sub, map_mul, map_neg, hσσ, hσd, hd, hdd, hα, hc, hdc] <;>
      noncomm_ring
