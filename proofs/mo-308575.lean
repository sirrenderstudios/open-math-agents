-- Upstream: statements/mo-308575.lean (declaration OMA.S_mo_308575.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_308575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308575.main := by
  intro G _
  exact ⟨lowerCentralSeries_one, derivedSeries_one G, inferInstance,
    fun x y => mul_comm (G := Abelianization G) x y, ⟨MulEquiv.refl _⟩⟩
