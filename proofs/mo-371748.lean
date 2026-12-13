-- Upstream: statements/mo-371748.lean (declaration OMA.S_mo_371748.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_371748
import Mathlib

open OMA.S_mo_371748

theorem OMA.solution : type_of% @OMA.S_mo_371748.main := by
  constructor
  · intro k G V _ _ _ _
    exact ⟨MonoidAlgebra.lift k (V →ₗ[k] V) G⟩
  · intro k G V W _ _ _ _ _ _ ρV ρW f
    constructor
    · intro h a
      refine MonoidAlgebra.induction_on (motive := fun a => f ∘ₗ MonoidAlgebra.lift k (V →ₗ[k] V) G ρV a = MonoidAlgebra.lift k (W →ₗ[k] W) G ρW a ∘ₗ f) a ?_ ?_ ?_
      · intro g
        simpa using h g
      · intro a b ha hb
        beta_reduce at ha hb ⊢
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      · intro r a ha
        beta_reduce at ha ⊢
        rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, ha]
    · intro h g
      have h' := h (MonoidAlgebra.of k G g)
      simpa using h'
