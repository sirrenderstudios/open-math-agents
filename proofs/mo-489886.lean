-- Upstream: statements/mo-489886.lean (declaration OMA.S_mo_489886.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489886
import Mathlib

open OMA.S_mo_489886

theorem OMA.solution : type_of% @OMA.S_mo_489886.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro R _ _ D ε t hεD ht htDD B hB n m l f g h k a b κ h0 h1
    obtain ⟨r1, r2, r3, r4⟩ := hB
    have hεit : ∀ (j : ℕ) (z : R), j ≠ 0 → ε ((⇑D)^[j] z) = 0 := by
      intro j z hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      exact hεD _
    have hBsum : ∀ (x : R) (N : ℕ) (u v : Fin N → R) (j : ℕ),
        B x (current D u v) j = ∑ i, B x (v i * D (u i)) j := by
      intro x N u v j
      simp only [current, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    -- ε kills B y (current) 0
    have hA : ∀ (y : R) (N : ℕ) (u v : Fin N → R), ε (B y (current D u v) 0) = 0 := by
      intro y N u v
      rw [hBsum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [r1, r2, map_add, map_mul, map_mul, hεD, hεD]
      ring
    have hskew : ∀ x y : R, ε (B x y 0) = -ε (B y x 0) := by
      intro x y
      rw [r4, map_neg, map_sum]
      congr 1
      have : ∀ j ∈ (B y x).support, ε ((-1 : R) ^ j * (⇑D)^[j] (B y x j)) =
          if j = 0 then ε (B y x 0) else 0 := by
        intro j _
        split_ifs with hj
        · subst hj; simp
        · rw [map_mul, hεit j _ hj, mul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with hs
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hs, map_zero]
    have hX : ∀ (N : ℕ) (u v : Fin N → R) (z : R), ε (B (current D u v) z 0) = 0 := by
      intro N u v z
      rw [hskew, hA, neg_zero]
    have hκ : κ = 0 := by
      have e := congrArg ε h1
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at e
      rw [← e, hBsum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [r1, r3, map_add, map_mul, map_mul, map_add, hεD, hεD, hX]
      ring
    refine ⟨hκ, ?_⟩
    have htcur : ∀ (N : ℕ) (u v : Fin N → R),
        t (current D u v) = ∑ i, ε (v i) * t (D (u i)) := by
      intro N u v
      simp only [current, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ht, hεD, zero_mul, add_zero]
    have htD2 : ∀ u v : R, t (D (u * D v)) = 0 := by
      intro u v
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, ht, ht]
      simp only [htDD, hεD]
      ring
    have htB : ∀ (z : R) (N : ℕ) (u v : Fin N → R), t (D (B z (current D u v) 0)) = 0 := by
      intro z N u v
      rw [hBsum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [r1, r2, map_add, map_add, htD2, htD2, add_zero]
    have htit : ∀ (j : ℕ) (w : R), j ≠ 0 → t ((⇑D)^[j + 1] w) = 0 := by
      intro j w hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact htDD _
    have htX : ∀ (z : R), t (D (B (current D f g) z 0)) = 0 := by
      intro z
      rw [r4, map_neg, map_sum, map_neg, map_sum, neg_eq_zero]
      have : ∀ j ∈ (B z (current D f g)).support,
          t (D ((-1 : R) ^ j * (⇑D)^[j] (B z (current D f g) j))) = 0 := by
        intro j _
        have hz : t (D ((⇑D)^[j] (B z (current D f g) j))) = 0 := by
          rcases Nat.eq_zero_or_pos j with hj | hj
          · subst hj; exact htB z n f g
          · rw [← Function.iterate_succ_apply' (⇑D)]; exact htit j _ (by omega)
        rcases neg_one_pow_eq_or R j with hs | hs <;> rw [hs] <;> simp [hz]
      exact Finset.sum_eq_zero this
    have key : t (B (current D f g) (current D h k) 0) = 0 := by
      rw [hBsum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [r1, r2, map_add, ht, ht]
      simp only [hX, hεD, htX]
      ring
    rw [h0, htcur] at key
    exact key
  · rintro ⟨f, g, h, k, hf, hg, hfk⟩
    have z : ∀ p : Polynomial K, Polynomial.derivative p = -p → p = 0 := by
      intro p hp
      by_contra hne
      have h1 := Polynomial.natDegree_derivative_lt (p := p)
      rw [hp, Polynomial.natDegree_neg] at h1
      by_cases hd : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.derivative_C] at hp
        apply hne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        have := congrArg Neg.neg hp
        simp only [neg_zero, neg_neg] at this
        exact this.symm
      · exact absurd (h1 hd) (lt_irrefl _)
    rw [z f hf, z g hg] at hfk
    simp at hfk
