import OMAStatements.S_mo_508331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H _ _ _ V hV
  haveI : IsClosed (V : Set H) := hV
  haveI : CompleteSpace V := IsClosed.completeSpace_coe (s := (V : Set H))
  have key : ∀ (u : H) (v : V),
      inner ℝ ((V.orthogonalProjectionOnto u : V) : H) (v : H) = inner ℝ u (v : H) := by
    intro u v
    have h := V.starProjection_inner_eq_zero u v v.2
    rw [inner_sub_left, sub_eq_zero] at h
    rw [h]; rfl
  refine ⟨fun u => V.orthogonalProjectionOnto u, key, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    funext u
    have h : ∀ v : V,
        inner ℝ ((Q u : H) - (V.orthogonalProjectionOnto u : H)) (v : H) = 0 := fun v => by
      rw [inner_sub_left, hQ u v, key u v, sub_self]
    have h2 := h (Q u - V.orthogonalProjectionOnto u)
    rw [Submodule.coe_sub, inner_self_eq_zero, sub_eq_zero] at h2
    exact Subtype.ext h2
  · intro u
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self _
  · intro u
    exact V.norm_orthogonalProjectionOnto_apply_le u
  · intro u w
    calc inner ℝ ((V.orthogonalProjectionOnto u : V) : H) w
        = inner ℝ w ((V.orthogonalProjectionOnto u : V) : H) := real_inner_comm _ _
      _ = inner ℝ ((V.orthogonalProjectionOnto w : V) : H) ((V.orthogonalProjectionOnto u : V) : H) :=
          (key w (V.orthogonalProjectionOnto u)).symm
      _ = inner ℝ ((V.orthogonalProjectionOnto u : V) : H) ((V.orthogonalProjectionOnto w : V) : H) :=
          real_inner_comm _ _
      _ = inner ℝ u ((V.orthogonalProjectionOnto w : V) : H) := key u (V.orthogonalProjectionOnto w)
