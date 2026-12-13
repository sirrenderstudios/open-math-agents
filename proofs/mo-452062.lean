import OMAStatements.S_mo_452062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452062.main := by
  intro k _ _
  have heps : (DualNumber.eps : DualNumber k) ≠ 0 := fun h => by
    have h1 := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
    exact one_ne_zero h1
  refine ⟨fun hred => ?_, ?_, ?_⟩
  · haveI := hred
    exact heps (IsNilpotent.eq_zero ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩)
  · rintro ⟨g, hg⟩
    have h0 := RingHom.congr_fun hg DualNumber.eps
    have h1 : g (TrivSqZeroExt.fst (DualNumber.eps : DualNumber k)) = DualNumber.eps := h0
    rw [DualNumber.fst_eps, map_zero] at h1
    exact heps h1.symm
  · intro R _ _ f
    have hinr : ∀ s : k, f (TrivSqZeroExt.inr s) = 0 := fun s =>
      IsNilpotent.eq_zero ⟨2, by rw [← map_pow]; simp [pow_two]⟩
    refine ⟨hinr 1, f.comp (TrivSqZeroExt.inlHom k k), ?_, ?_⟩
    · refine RingHom.ext fun x => ?_
      show f (TrivSqZeroExt.inl x.fst) = f x
      conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x]
      rw [map_add, hinr, add_zero]
    · intro g hg
      refine RingHom.ext fun r => ?_
      have h0 := RingHom.congr_fun hg (TrivSqZeroExt.inl r)
      have h1 : g (TrivSqZeroExt.fst (TrivSqZeroExt.inl r : DualNumber k)) =
          f (TrivSqZeroExt.inl r) := h0
      rw [TrivSqZeroExt.fst_inl] at h1
      exact h1
