import OMAStatements.S_mo_355788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  let K := φ.ker
  let ψ : F →* MulAut (Abelianization K) :=
    { toFun := fun x => (MulAut.conjNormal x : K ≃* K).abelianizationCongr
      map_one' := by
        refine MulEquiv.ext fun a => ?_
        induction a using QuotientGroup.induction_on with
        | H m =>
          show Abelianization.of _ = Abelianization.of m
          congr 1
          exact Subtype.ext (by simp)
      map_mul' := by
        intro x y
        refine MulEquiv.ext fun a => ?_
        induction a using QuotientGroup.induction_on with
        | H m =>
          show Abelianization.of _ = Abelianization.of _
          congr 1
          exact Subtype.ext (by simp [mul_assoc]) }
  have hψ : ∀ x (k : K), ψ x (Abelianization.of k) =
      Abelianization.of (MulAut.conjNormal x k) := fun x k => rfl
  have hle : K ≤ ψ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H m =>
      show ψ k (Abelianization.of m) = Abelianization.of m
      rw [hψ]
      have e : MulAut.conjNormal k m = (⟨k, hk⟩ : K) * m * (⟨k, hk⟩ : K)⁻¹ :=
        Subtype.ext (by simp)
      rw [e, map_mul, map_mul, map_inv]
      exact mul_inv_cancel_comm _ _
  let ρ : π →* MulAut (Abelianization K) :=
    (QuotientGroup.lift K ψ hle).comp
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
  have key : ∀ x, ρ (φ x) = ψ x := by
    intro x
    have e : (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ x) = (x : F ⧸ K) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, QuotientGroup.lift_mk]
  refine ⟨ρ, fun x k => ?_, fun ρ' hρ' => ?_⟩
  · rw [key]
    exact congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x k))
  · apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H m =>
      show ρ' (φ x) (Abelianization.of m) = ρ (φ x) (Abelianization.of m)
      rw [hρ' x m, key]
      exact (congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x m))).symm
