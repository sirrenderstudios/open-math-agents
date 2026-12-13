import OMAStatements.S_mo_151909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151909.main := by
  intro E _ _ _ H _ Ψ
  obtain ⟨k, hk⟩ : ∃ k : H, ∀ f : H, Ψ f = inner ℂ k f :=
    ⟨(InnerProductSpace.toDual ℂ H).symm Ψ, fun f => InnerProductSpace.toDual_symm_apply.symm⟩
  refine ⟨k, ⟨hk, fun f => ?_⟩, fun k' hk' => ?_⟩
  · rw [hk]
    show inner ℂ (k : E) (H.starProjection f) = inner ℂ (k : E) f
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 k.2]
  · exact ext_inner_right ℂ (fun v => by rw [← hk'.1 v, hk v])
