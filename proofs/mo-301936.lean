-- Upstream: statements/mo-301936.lean (declaration OMA.S_mo_301936.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_301936
import Mathlib

open OMA.S_mo_301936

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [MonoidHom.mem_ker]
  · exact (MulAut.conj h).injective.of_comp_iff θ
  · apply Abelianization.hom_ext
    ext a
    simp [Abelianization.map_of, map_mul, map_inv, mul_comm]
  · intro K _ ρ x; simp [map_mul, map_inv]
  · intro g; ext x; simp [map_mul, map_inv]
