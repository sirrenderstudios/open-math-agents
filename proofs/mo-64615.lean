-- Upstream: statements/mo-64615.lean (declaration OMA.S_mo_64615.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_64615
import Mathlib

open OMA.S_mo_64615

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F hα hα' hβ hβ' hF hF'
  let d : ∀ e : K ≃* K, Continuous e → Continuous e.symm →
      MulAut (ContinuousMonoidHom K Circle) := fun e h h' =>
    { toFun := fun χ => χ.comp ⟨e.toMonoidHom, h⟩
      invFun := fun χ => χ.comp ⟨e.symm.toMonoidHom, h'⟩
      left_inv := fun χ => by
        refine ContinuousMonoidHom.ext fun k => ?_
        exact congrArg χ (e.apply_symm_apply k)
      right_inv := fun χ => by
        refine ContinuousMonoidHom.ext fun k => ?_
        exact congrArg χ (e.symm_apply_apply k)
      map_mul' := fun χ ψ => by
        ext k
        rfl }
  refine ⟨d α hα hα', d β hβ hβ', d F hF hF', fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun h χ => ?_⟩
  rw [MulEquiv.eq_symm_apply]
  refine ContinuousMonoidHom.ext fun k => ?_
  show χ (α (F k)) = χ (F (β k))
  rw [h, MulEquiv.symm_apply_apply]
