-- Upstream: statements/mo-136616.lean (declaration OMA.S_mo_136616.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_136616
import Mathlib

open DualNumber

lemma OMA.mo136616_fst_zero {k : Type} [Field k] (e : DualNumber k) (h : e * e = 0) :
    TrivSqZeroExt.fst e = 0 := by
  have := congrArg TrivSqZeroExt.fst h
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_136616.main := by
  intro k _
  have hS : Subsingleton (k →ₐ[k] DualNumber k) := inferInstance
  let E : (DualNumber k →ₐ[k] DualNumber k) ≃ k :=
    { toFun := fun f => TrivSqZeroExt.snd (f ε)
      invFun := fun b => DualNumber.lift ⟨(Algebra.ofId k _, (b • ε : DualNumber k)),
        by simp, fun a => Commute.all _ _⟩
      left_inv := fun f => by
        apply DualNumber.algHom_ext
        have h0 := OMA.mo136616_fst_zero (f ε) (by rw [← map_mul, eps_mul_eps, map_zero])
        rw [DualNumber.lift_apply_eps]
        ext <;> simp [h0]
      right_inv := fun b => by simp }
  refine ⟨fun S _ _ _ f => ?_, hS, ⟨E⟩, ?_⟩
  · have h : f ε = 0 := by
      apply IsReduced.eq_zero
      exact ⟨2, by rw [pow_two, ← map_mul, eps_mul_eps, map_zero]⟩
    refine ⟨h, DualNumber.algHom_ext ?_⟩
    simp [h]
  · rintro ⟨g⟩
    have : E.symm 0 = E.symm 1 := g.symm.injective (Subsingleton.elim _ _)
    exact zero_ne_one (E.symm.injective this)
