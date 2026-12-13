-- Upstream: statements/mo-119341.lean (declaration OMA.S_mo_119341.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_119341
import Mathlib

open OMA.S_mo_119341

theorem OMA.solution : type_of% @OMA.S_mo_119341.main := by
  intro k R M _ _ _ _ _ _ _
  have key : ∀ f : R →ₗ[k] M, f ∈ LinearMap.ker (hochschildD1 k R M) ↔
      ∀ a b, f (a * b) = a • f b + b • f a := by
    intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro h a b
      have := LinearMap.congr_fun (LinearMap.congr_fun h a) b
      change f (a * b) - a • f b - b • f a = 0 at this
      rw [sub_sub, sub_eq_zero] at this
      exact this
    · intro h
      ext a b
      change f (a * b) - a • f b - b • f a = 0
      rw [h, sub_sub, sub_self]
  let e : LinearMap.ker (hochschildD1 k R M) ≃ₗ[k] Derivation k R M :=
    { toFun := fun f => Derivation.mk' f.1 ((key f.1).1 f.2)
      invFun := fun D => ⟨D.toLinearMap, (key _).2 fun a b => D.leibniz a b⟩
      map_add' := fun _ _ => Derivation.ext fun _ => rfl
      map_smul' := fun _ _ => Derivation.ext fun _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => Derivation.ext fun _ => rfl }
  exact ⟨⟨e⟩, ⟨(KaehlerDifferential.linearMapEquivDerivation k R).symm⟩⟩
