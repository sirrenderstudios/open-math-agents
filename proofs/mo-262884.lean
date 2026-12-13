-- Upstream: statements/mo-262884.lean (declaration OMA.S_mo_262884.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_262884
import Mathlib

open OMA.S_mo_262884

theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C _ S T
  unfold llp rlp
  refine ⟨⟨fun h g hg f hf => h hf g hg, fun h f hf g hg => h hg f hf⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx g hg
      exact hx g (fun f hf => hf g hg)
    · intro hx g hg
      exact hg x hx
  · ext y
    constructor
    · intro hy f hf
      exact hy f (fun g hg => hg f hf)
    · intro hy f hf
      exact hf y hy
