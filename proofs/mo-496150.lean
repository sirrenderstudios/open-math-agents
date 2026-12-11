-- Upstream: statements/mo-496150.lean (declaration OMA.S_mo_496150.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_496150
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496150.main := by
  intro G _ v hmul hinv hpow p hp a n c
  constructor
  · intro hc
    refine ⟨(p ^ (-(a + n)))⁻¹ * c, ?_, by group⟩
    rw [hmul, hinv, hpow, hp, hc]
    ring
  · rintro ⟨u, hu, rfl⟩
    rw [hmul, hpow, hp, hu]
    ring
