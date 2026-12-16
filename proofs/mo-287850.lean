-- Upstream: statements/mo-287850.lean (declaration OMA.S_mo_287850.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_287850
import Mathlib

open OMA.S_mo_287850

namespace OMA.Aux_mo_287850

theorem defect_eq {R : Type*} [NormedCommRing R] (a : R) (x : ℕ → R) :
    defect a x = Function.update x 0 (x 0 * a) := by
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [defect, rankOne]
    ring
  · simp [defect, rankOne, hm, Pi.single_apply]

theorem defect_inj {R : Type*} [NormedCommRing R] (a : R) (ha : ∀ r : R, r * a = 0 → r = 0) :
    Function.Injective (defect a) := by
  intro x y hxy
  rw [defect_eq, defect_eq] at hxy
  have h0 := congrFun hxy 0
  simp only [Function.update_self] at h0
  have hx0 : x 0 = y 0 := sub_eq_zero.mp (ha _ (by rw [sub_mul, h0, sub_self]))
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · exact hx0
  · have := congrFun hxy m
    simpa [hm] using this

end OMA.Aux_mo_287850

open OMA.Aux_mo_287850 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p _
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · let a : ContinuousMap (OnePoint ℕ) ℚ_[p] := OnePoint.continuousMapMkNat (fun n => (p : ℚ_[p]) ^ n) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1)
    have hA : ∀ n : ℕ, a n = (p : ℚ_[p]) ^ n := fun n => rfl
    have hAinf : a OnePoint.infty = 0 := rfl
    have hzero : ∀ r : ContinuousMap (OnePoint ℕ) ℚ_[p], r * a = 0 → r = 0 := by
      intro r hr
      have hn : ∀ n : ℕ, r n = 0 := by
        intro n
        have := congrArg (fun g : ContinuousMap (OnePoint ℕ) ℚ_[p] => g n) hr
        simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, hA] at this
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hp0)
      ext x
      induction x using OnePoint.rec with
      | infty =>
        have ht := (OnePoint.continuous_iff_from_nat r).mp r.continuous
        simp only [hn] at ht
        exact (tendsto_nhds_unique ht tendsto_const_nhds)
      | coe n => exact hn n
    refine ⟨a, defect_inj a hzero, ?_⟩
    intro hclosed
    let R := ContinuousMap (OnePoint ℕ) ℚ_[p]
    let S : Submodule ℚ_[p] R := LinearMap.range (LinearMap.mulLeft ℚ_[p] a)
    have hSmem : ∀ r : R, r ∈ S ↔ Pi.single (0 : ℕ) r ∈ Set.range (defect a) := by
      intro r
      constructor
      · rintro ⟨g, rfl⟩
        refine ⟨Pi.single 0 g, ?_⟩
        rw [defect_eq]
        funext m
        rcases eq_or_ne m 0 with rfl | hm
        · simp [mul_comm]
        · simp [hm]
      · rintro ⟨x, hx⟩
        rw [defect_eq] at hx
        have := congrFun hx 0
        simp only [Function.update_self, Pi.single_eq_same] at this
        exact ⟨x 0, by simp [← this, mul_comm]⟩
    have hcs : Continuous fun r : R => (Pi.single (0 : ℕ) r : ℕ → R) := by
      refine continuous_pi fun m => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [Pi.single_eq_same]; exact continuous_id'
      · simpa [hm] using continuous_const
    have hSclosed : IsClosed (S : Set R) := by
      have : (S : Set R) = (fun r : R => (Pi.single (0 : ℕ) r : ℕ → R)) ⁻¹' Set.range (defect a) := by
        ext r; exact hSmem r
      rw [this]; exact hclosed.preimage hcs
    have : CompleteSpace S := hSclosed.completeSpace_coe
    let T : R →L[ℚ_[p]] S :=
      { toLinearMap := (LinearMap.mulLeft ℚ_[p] a).rangeRestrict
        cont := by
          apply Continuous.subtype_mk
          exact continuous_const.mul continuous_id }
    have hTinj : Function.Injective T := by
      intro g h hgh
      have := congrArg Subtype.val hgh
      have h2 : (g - h) * a = 0 := by
        have e : a * g = a * h := this
        rw [sub_mul, mul_comm g, mul_comm h, e, sub_self]
      exact sub_eq_zero.mp (hzero _ h2)
    have hTsurj : Function.Surjective T := by
      rintro ⟨r, g, rfl⟩
      exact ⟨g, rfl⟩
    let E := ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hTinj) (LinearMap.range_eq_top.mpr hTsurj)
    let e : ℕ → R := fun n => OnePoint.continuousMapMkNat (fun m => if m = n then (1 : ℚ_[p]) else 0)
      0 (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop n] with m hm
        simp [hm.ne']))
    have hen : ∀ n, 1 ≤ ‖e n‖ := by
      intro n
      have := ContinuousMap.norm_coe_le_norm (e n) (n : OnePoint ℕ)
      have h1 : (e n) (n : OnePoint ℕ) = 1 := by
        show (if n = n then (1 : ℚ_[p]) else 0) = 1
        simp
      rw [h1, norm_one] at this
      exact this
    have hTe : ∀ n, ‖T (e n)‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
      intro n
      show ‖a * e n‖ ≤ _
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      induction x using OnePoint.rec with
      | infty =>
        show ‖a OnePoint.infty * e n OnePoint.infty‖ ≤ _
        rw [hAinf, zero_mul, norm_zero]
        positivity
      | coe m =>
        show ‖(p : ℚ_[p]) ^ m * (if m = n then (1 : ℚ_[p]) else 0)‖ ≤ _
        split_ifs with hmn
        · subst hmn; simp
        · simp only [mul_zero, norm_zero]; positivity
    have hbd : ∀ n, 1 ≤ ‖(E.symm : S →L[ℚ_[p]] R)‖ * ‖(p : ℚ_[p])‖ ^ n := by
      intro n
      have h1 : e n = E.symm (T (e n)) := by
        rw [show T (e n) = E (e n) from rfl, E.symm_apply_apply]
      calc (1 : ℝ) ≤ ‖e n‖ := hen n
        _ = ‖E.symm (T (e n))‖ := by rw [← h1]
        _ ≤ ‖(E.symm : S →L[ℚ_[p]] R)‖ * ‖T (e n)‖ := (E.symm : S →L[ℚ_[p]] R).le_opNorm _
        _ ≤ ‖(E.symm : S →L[ℚ_[p]] R)‖ * ‖(p : ℚ_[p])‖ ^ n :=
          mul_le_mul_of_nonneg_left (hTe n) (norm_nonneg _)
    have ht : Tendsto (fun n : ℕ => ‖(E.symm : S →L[ℚ_[p]] R)‖ * ‖(p : ℚ_[p])‖ ^ n) atTop
        (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1).const_mul
        ‖(E.symm : S →L[ℚ_[p]] R)‖
      simpa using this
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
    linarith [hbd n]
  · refine ⟨(p : ℤ_[p]), defect_inj _ ?_, ?_⟩
    · intro r hr
      have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      exact (mul_eq_zero.mp hr).resolve_right hp
    · intro hs
      obtain ⟨x, hx⟩ := hs (Pi.single 0 1)
      rw [defect_eq] at hx
      have := congrFun hx 0
      simp only [Function.update_self, Pi.single_eq_same] at this
      have hn := congrArg norm this
      rw [norm_mul, PadicInt.norm_p, norm_one] at hn
      have h1 := PadicInt.norm_le_one (x 0)
      have hp2 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp2
      nlinarith [norm_nonneg (x 0), inv_pos.mpr (show (0:ℝ) < p by linarith)]
