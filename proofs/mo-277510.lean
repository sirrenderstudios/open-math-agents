-- Upstream: statements/mo-277510.lean (declaration OMA.S_mo_277510.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_277510
import Mathlib

open OMA.S_mo_277510

theorem OMA.solution : type_of% @OMA.S_mo_277510.main := by
  intro V _ _ _ mu s
  exact ⟨fun x y hs hx hy hxs hys => hs.eq_of_isMinOn hx hy hxs hys,
    fun hc hne hco => hc.exists_isMinOn hne hco⟩
