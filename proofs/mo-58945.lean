-- Upstream: statements/mo-58945.lean (declaration OMA.S_mo_58945.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_58945
import Mathlib

open OMA.S_mo_58945

namespace OMA.H58945
open MvPolynomial

noncomputable def back {K : Type} [Field K] (b : Module.Basis (Fin 4) K (Fin 4 → K)) :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval fun k => ∑ l, C (b.repr (Pi.single l 1) k) * X l

lemma back_inBasis {K : Type} [Field K] (b : Module.Basis (Fin 4) K (Fin 4 → K))
    (f : MvPolynomial (Fin 4) K) : back b (inBasis b f) = f := by
  unfold inBasis
  rw [comp_aeval_apply]
  conv_rhs => rw [← aeval_X_left_apply f]
  congr 2
  funext j
  simp only [back, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  have : ∀ l, ∑ k, b k j * b.repr (Pi.single l 1) k = (Pi.single l 1 : Fin 4 → K) j := by
    intro l
    conv_rhs => rw [← b.sum_repr (Pi.single l 1)]
    simp [Finset.sum_apply, mul_comm]
  simp_rw [this]
  simp [Pi.single_apply]

end OMA.H58945

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_58945.main := by
  intro K _ p hp0 hpd
  constructor
  · intro hspan
    have hlt : Submodule.span K (Set.range p) < ⊤ := lt_top_iff_ne_top.mpr hspan
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    have hφp : ∀ i, φ (p i) = 0 := by
      intro i
      have : φ (p i) ∈ (Submodule.span K (Set.range p)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [hmap] at this; simpa using this
    let c : Fin 4 → K := fun j => φ (fun k => if j = k then 1 else 0)
    have hφc : ∀ v : Fin 4 → K, φ v = ∑ j, v j * c j := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      simp [map_sum, c]
    obtain ⟨j0, hj0⟩ : ∃ j, c j ≠ 0 := by
      by_contra h
      push Not at h
      apply hφ
      ext v
      simp [hφc, h]
    refine ⟨1, fun _ => 1, Or.inl one_ne_zero, ⟨∑ j, C (c j) * X j, ?_, ?_, ?_⟩, ?_⟩
    · intro hf
      have := congrArg (coeff (Finsupp.single j0 1)) hf
      rw [coeff_sum] at this
      simp only [coeff_C_mul, coeff_X', Finsupp.single_left_inj one_ne_zero] at this
      simp at this
      exact hj0 this
    · exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
    · intro b i j hbj a ha
      have hcoeff : coeff a (inBasis b (∑ j, C (c j) * X j)) =
          ∑ k, φ (b k) * (if Finsupp.single k 1 = a then 1 else 0) := by
        simp only [inBasis, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, coeff_sum,
          coeff_C_mul, coeff_X', hφc]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      have haj : a j = 0 := by
        by_contra hne
        rw [mem_support_iff, hcoeff] at ha
        apply ha
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = j
        · subst hk; rw [hbj, hφp, zero_mul]
        · rw [if_neg]; · simp
          rintro rfl
          apply hne
          simp [Finsupp.single_apply, hk]
      simp [haj]
    · simp [anticanonicalSquarePairing]
  · rintro ⟨d, m, hne, ⟨f, hf0, hfh, hcond⟩, hpair⟩
    intro hspan'
    have hli : LinearIndependent K p :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge (by simp)
    let b := Module.Basis.mk hli hspan'.ge
    have hb : ∀ i, b i = p i := fun i => Module.Basis.mk_apply _ _ _
    have hFf : OMA.H58945.back b (inBasis b f) = f := OMA.H58945.back_inBasis b f
    have hF0 : inBasis b f ≠ 0 := by
      intro h; apply hf0; rw [← hFf, h, map_zero]
    have hsum : ∑ i, m i = 4 * (d : ℤ) := by
      unfold anticanonicalSquarePairing at hpair; linarith
    have hzero : ∀ a ∈ (inBasis b f).support, a = 0 := by
      intro a ha
      have h1 : ∀ i, m i + (a i : ℤ) ≤ d := fun i => hcond b i i (hb i) a ha
      have h2 : ∑ i, (m i + (a i : ℤ)) ≤ ∑ _i : Fin 4, (d : ℤ) :=
        Finset.sum_le_sum fun i _ => h1 i
      rw [Finset.sum_add_distrib, hsum] at h2
      simp at h2
      ext i
      have := Finset.single_le_sum (fun j _ => (Nat.cast_nonneg (a j) : (0 : ℤ) ≤ a j))
        (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    have htd : (inBasis b f).totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro a ha x
      rw [hzero a ha]; rfl
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    have hfC : f = C (coeff 0 (inBasis b f)) := by
      rw [← hFf, htd]; simp [OMA.H58945.back]
    have hd : d = 0 := by
      have := hfh.totalDegree hf0
      rw [hfC, totalDegree_C] at this
      exact this.symm
    obtain ⟨a, ha⟩ := ne_zero_iff.mp hF0
    have ha0 := hzero a (mem_support_iff.mpr ha)
    have hm : ∀ i, m i ≤ 0 := by
      intro i
      have := hcond b i i (hb i) a (mem_support_iff.mpr ha)
      rw [ha0, hd] at this
      simpa using this
    rw [hd] at hsum
    simp [Fin.sum_univ_four] at hsum
    have hm0 : m = 0 := by
      have := hm 0; have := hm 1; have := hm 2; have := hm 3
      funext i
      fin_cases i <;> simp <;> omega
    rcases hne with h | h
    · exact h hd
    · exact h hm0
