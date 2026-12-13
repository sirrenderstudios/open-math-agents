-- Upstream: statements/mo-280625.lean (declaration OMA.S_mo_280625.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_280625
import Mathlib

open OMA.S_mo_280625

theorem OMA.solution : type_of% @OMA.S_mo_280625.main := by
  intro G F _ _ n ρ
  refine ⟨Subalgebra.centralizer F (Set.range fun g : G => ((ρ g : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F)), ?_⟩
  ext φ
  constructor
  · intro h g
    exact h _ ⟨g, rfl⟩
  · intro h
    show ∀ m ∈ Set.range (fun g : G => ((ρ g : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F)), m * φ = φ * m
    rintro _ ⟨g, rfl⟩
    exact h g
