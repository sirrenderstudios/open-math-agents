-- Upstream: statements/mo-487643.lean (declaration OMA.S_mo_487643.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_487643
import Mathlib

open OMA.S_mo_487643

theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p _
  classical
  haveI := Fintype.ofFinite (GaloisField p 2)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p 2 (by norm_num)]
  · let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 2) (GaloisField.finrank p (by norm_num))
    exact ⟨Units.map (Algebra.leftMulMatrix b).toRingHom.toMonoidHom, Units.map_injective (Algebra.leftMulMatrix_injective b)⟩
