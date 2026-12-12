-- Upstream: statements/mo-323430.lean (declaration OMA.S_mo_323430.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_323430
import Mathlib

open OMA.S_mo_323430

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro h
  have : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr h
  have hc : Countable (ℕ → ℤ) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℤ)
  obtain ⟨m, hm⟩ := hf (fun n => f n n + 1)
  have := congrFun hm m
  omega
