-- Upstream: statements/mo-287595.lean (declaration OMA.S_mo_287595.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_287595
import Mathlib

open OMA.S_mo_287595

theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E h0 hnat A _ _ a
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (E (Polynomial K) Polynomial.X).isUnit
  have h1 := hnat (Polynomial K) K (Polynomial.aeval (0 : K)) Polynomial.X
  rw [← hr, Polynomial.aeval_X, h0] at h1
  simp only [Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Units.val_one] at h1
  have h2 := hnat (Polynomial K) A (Polynomial.aeval a) Polynomial.X
  rw [← hr, h1, Polynomial.aeval_X] at h2
  simp only [map_one] at h2
  exact Units.ext h2.symm
