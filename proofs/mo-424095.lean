-- Upstream: statements/mo-424095.lean (declaration OMA.S_mo_424095.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_424095
import Mathlib

open OMA.S_mo_424095

namespace OMA.H_mo_424095

open scoped ComplexConjugate

theorem mc (u : ℂ) (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

theorem cm (u : ℂ) (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [mul_comm]; exact mc u hu

theorem nU (u : U) : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.2

theorem nD (d : D) : ‖d.val‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2

noncomputable def F1 (x : D × U) : S3 :=
  ⟨(x.1.val * conj x.2.val, x.2.val), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, Complex.norm_conj, nU, mul_one]
    exact max_eq_right (nD x.1)⟩

noncomputable def F2 (y : U × D) : S3 :=
  ⟨(y.1.val, y.2.val * conj y.1.val), by
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, Complex.norm_conj, nU, mul_one]
    exact max_eq_left (nD y.2)⟩

noncomputable def F : (D × U) ⊕ (U × D) → S3 := Sum.elim F1 F2

theorem F1_cont : Continuous F1 := by
  unfold F1
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuous_subtype_val.comp continuous_fst).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))
  · exact continuous_subtype_val.comp continuous_snd

theorem F2_cont : Continuous F2 := by
  unfold F2
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_subtype_val.comp continuous_fst
  · exact (continuous_subtype_val.comp continuous_snd).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst))

theorem F_surj : Function.Surjective F := by
  rintro ⟨⟨a, b⟩, hab⟩
  rw [mem_sphere_zero_iff_norm, Prod.norm_mk] at hab
  by_cases hb : ‖b‖ = 1
  · have ha : ‖a‖ ≤ 1 := hab ▸ le_max_left _ _
    refine ⟨.inl (⟨a * b, ?_⟩, ⟨b, mem_sphere_zero_iff_norm.mpr hb⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, hb, mul_one]; exact ha
    · apply Subtype.ext
      simp only [F, Sum.elim_inl, F1]
      rw [mul_assoc, mc b hb, mul_one]
  · have hb' : ‖b‖ ≤ 1 := hab ▸ le_max_right _ _
    have ha : ‖a‖ = 1 := by
      rcases le_total ‖a‖ ‖b‖ with h | h
      · rw [max_eq_right h] at hab; exact absurd hab hb
      · rw [max_eq_left h] at hab; exact hab
    refine ⟨.inr (⟨a, mem_sphere_zero_iff_norm.mpr ha⟩, ⟨b * a, ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, ha, mul_one]; exact hb'
    · apply Subtype.ext
      simp only [F, Sum.elim_inr, F2]
      rw [mul_assoc, mc a ha, mul_one]

end OMA.H_mo_424095

open OMA.H_mo_424095 in
open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_424095.main := by
  have hcont : Continuous F := Continuous.sumElim F1_cont F2_cont
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  refine ⟨F, IsClosedMap.isQuotientMap (hcont.isClosedMap) hcont F_surj, ?_, ?_, ?_⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    simp only [F, Sum.elim_inl, F1, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hw : w = w' := Subtype.ext h2
    subst hw
    have : z.val = z'.val := by
      have := congrArg (· * w.val) h1
      simp only [mul_assoc, cm w.val (nU w), mul_one] at this
      exact this
    rw [Subtype.ext this]
  · rintro ⟨v, y⟩ ⟨v', y'⟩ h
    simp only [F, Sum.elim_inr, F2, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hv : v = v' := Subtype.ext h1
    subst hv
    have : y.val = y'.val := by
      have := congrArg (· * v.val) h2
      simp only [mul_assoc, cm v.val (nU v), mul_one] at this
      exact this
    rw [Subtype.ext this]
  · rintro ⟨z, w⟩ ⟨v, y⟩
    simp only [F, Sum.elim_inl, Sum.elim_inr, F1, F2, Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖z.val‖ = 1 := by
        have := nU v
        rw [← h1, norm_mul, Complex.norm_conj, nU w, mul_one] at this
        exact this
      refine ⟨hz, h1.symm, ?_⟩
      have := congrArg (· * v.val) h2
      simp only [mul_assoc, cm v.val (nU v), mul_one] at this
      rw [← this, ← h1, mul_comm z.val, ← mul_assoc, mc w.val (nU w), one_mul]
    · rintro ⟨hz, h1, h2⟩
      refine ⟨h1.symm, ?_⟩
      rw [h2, h1, map_mul, Complex.conj_conj, ← mul_assoc, mc z.val hz, one_mul]
