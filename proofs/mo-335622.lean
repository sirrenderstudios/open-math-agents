-- Upstream: statements/mo-335622.lean (declaration OMA.S_mo_335622.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_335622
import Mathlib

open OMA.S_mo_335622

theorem OMA.aux335622 (x0 x1 x2 x3 : ℤ) (n0 : 0 ≤ x0) (n1 : 0 ≤ x1) (n2 : 0 ≤ x2) (n3 : 0 ≤ x3)
    (h4 : (2 * x0 - x1 - x2 + x3) ^ 2 + (x1 - x2) ^ 2 + (x1 - x3) ^ 2
        + (x2 - x3) ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 4) :
    x0 ≤ 1 ∧ x1 ≤ 1 ∧ x2 ≤ 1 ∧ x3 ≤ 1 := by
  have c1 : x1 ≤ 1 := by
    by_contra hc
    have : 4 ≤ x1 ^ 2 := by nlinarith
    linarith [sq_nonneg (2 * x0 - x1 - x2 + x3), sq_nonneg (x1 - 2 * x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x3]
  have c2 : x2 ≤ 1 := by
    by_contra hc
    have : 4 ≤ x2 ^ 2 := by nlinarith
    linarith [sq_nonneg (2 * x0 - x1 - x2 + x3), sq_nonneg (x2 - 2 * x1), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x3]
  have c3 : x3 ≤ 1 := by
    by_contra hc
    have : 4 ≤ x3 ^ 2 := by nlinarith
    linarith [sq_nonneg (2 * x0 - x1 - x2 + x3), sq_nonneg (x3 - 2 * x1), sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg x2]
  have hw : (2 * x0 - x1 - x2 + x3) ^ 2 ≤ 4 := by
    linarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x2 - x3), sq_nonneg x2, sq_nonneg x1, sq_nonneg x3]
  have hw2 : 2 * x0 - x1 - x2 + x3 ≤ 2 := by nlinarith
  have c0 : x0 ≤ 2 := by omega
  refine ⟨?_, c1, c2, c3⟩
  clear hw hw2
  interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> interval_cases x0 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_335622.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n a r J d hd
    have key : ∀ (b : Fin n → Fin n → ℕ) (i j : Fin n),
        ((restrictArrows b J i j : ℕ) : ℤ) * d i * d j = (b i j : ℤ) * d i * d j := by
      intro b i j
      unfold restrictArrows
      by_cases hi : i ∈ J
      · by_cases hj : j ∈ J
        · simp [hi, hj]
        · simp [hi, hj, hd j hj]
      · simp [hi, hd i hi]
    unfold titsForm
    simp only [key]
  · intro n a r i j hij aii ajj aji aij rii rjj rij rji hw
    have := hw (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) ⟨i, by simp⟩
    have hji : j ≠ i := fun h => hij h.symm
    simp only [titsForm] at this
    push_cast at this
    simp only [add_pow_two, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, ite_pow, one_pow, ne_eq, not_false_eq_true, zero_pow,
      OfNat.ofNat_ne_zero, Finset.sum_const_zero] at this
    simp [hij, hji, aii, ajj, aji, rii, rjj, rij, rji] at this
    omega
  · rintro k _ c01 c02 c41 c42 c13 c23 ⟨h1, h2⟩
    refine ⟨0, c01, c02, c13 + c01, c01 - c41, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · linear_combination h1 - h2
    · ring
    · linear_combination -h1
  · intro i hi k hk j h1 h2
    have h0 : ∀ x : Fin 5, ¬ HasEdge ex5Arrows 3 x := by
      unfold HasEdge ex5Arrows
      decide
    have h3 : ∀ x : Fin 5, Reachable ex5Arrows 3 x → x = 3 := by
      intro x hx
      induction hx with
      | refl => rfl
      | tail _ hbc ih =>
        subst ih
        exact absurd hbc (h0 _)
    have h5 : ∀ j : Fin 5, j ≠ 3 → j ∈ ({0, 1, 2, 4} : Finset (Fin 5)) := by decide
    by_cases hj : j = 3
    · subst hj
      have := h3 k h2
      subst this
      exact absurd hk (by decide)
    · exact h5 j hj
  · rintro k _ ⟨z0, z1, z2, z4, h1, h2, h3, h4⟩
    have : (1 : k) = 0 := by linear_combination h1 - h2 - h3 + h4
    exact one_ne_zero this
  · intro hw
    have := hw ![1, 1, 1, 0, 1] ⟨0, by simp⟩
    revert this
    simp [titsForm, Fin.sum_univ_succ, ex5Arrows, ex5Rels]
  · unfold IsTriangular sq4Arrows
    decide
  · rintro k _ c01 c02 c13 c23 h
    unfold IsSq4Deriv at h
    refine ⟨0, c01, c02, c13 + c01, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · linear_combination -h
  · intro d ⟨i, hi⟩
    have e : titsForm sq4Arrows sq4Rels (fun i => (d i : ℤ)) =
        (d 0 : ℤ) ^ 2 + (d 1 : ℤ) ^ 2 + (d 2 : ℤ) ^ 2 + (d 3 : ℤ) ^ 2 - (d 0 : ℤ) * d 1
          - (d 0 : ℤ) * d 2 - (d 1 : ℤ) * d 3 - (d 2 : ℤ) * d 3 + (d 0 : ℤ) * d 3 := by
      simp [titsForm, Fin.sum_univ_succ, sq4Arrows, sq4Rels]
      ring
    rw [e]
    have hpos : (0 : ℤ) < (d 0 : ℤ) ^ 2 + (d 1 : ℤ) ^ 2 + (d 2 : ℤ) ^ 2 + (d 3 : ℤ) ^ 2 := by
      have hi' : (1 : ℤ) ≤ (d i : ℤ) := by exact_mod_cast hi
      have : (1 : ℤ) ≤ (d i : ℤ) ^ 2 := by nlinarith
      fin_cases i <;> simp at this <;> nlinarith [sq_nonneg (d 0 : ℤ), sq_nonneg (d 1 : ℤ), sq_nonneg (d 2 : ℤ), sq_nonneg (d 3 : ℤ)]
    by_contra hneg
    have h4 : (2 * (d 0 : ℤ) - d 1 - d 2 + d 3) ^ 2 + ((d 1 : ℤ) - d 2) ^ 2 + ((d 1 : ℤ) - d 3) ^ 2
        + ((d 2 : ℤ) - d 3) ^ 2 + (d 1 : ℤ) ^ 2 + (d 2 : ℤ) ^ 2 + (d 3 : ℤ) ^ 2 ≤ 0 := by
      nlinarith
    have a1 : (d 1 : ℤ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * (d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2), sq_nonneg ((d 1 : ℤ) - d 3), sq_nonneg ((d 2 : ℤ) - d 3), sq_nonneg (d 2 : ℤ), sq_nonneg (d 3 : ℤ)]
    have a2 : (d 2 : ℤ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * (d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2), sq_nonneg ((d 1 : ℤ) - d 3), sq_nonneg ((d 2 : ℤ) - d 3), sq_nonneg (d 1 : ℤ), sq_nonneg (d 3 : ℤ)]
    have a3 : (d 3 : ℤ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * (d 0 : ℤ) - d 1 - d 2 + d 3), sq_nonneg ((d 1 : ℤ) - d 2), sq_nonneg ((d 1 : ℤ) - d 3), sq_nonneg ((d 2 : ℤ) - d 3), sq_nonneg (d 2 : ℤ), sq_nonneg (d 1 : ℤ)]
    have b1 : (d 1 : ℤ) = 0 := by nlinarith [sq_nonneg (d 1 : ℤ)]
    have b2 : (d 2 : ℤ) = 0 := by nlinarith [sq_nonneg (d 2 : ℤ)]
    have b3 : (d 3 : ℤ) = 0 := by nlinarith [sq_nonneg (d 3 : ℤ)]
    rw [b1, b2, b3] at h4 hpos
    nlinarith
  · rintro d ⟨-, hq⟩
    have e : titsForm sq4Arrows sq4Rels (fun i => (d i : ℤ)) =
        (d 0 : ℤ) ^ 2 + (d 1 : ℤ) ^ 2 + (d 2 : ℤ) ^ 2 + (d 3 : ℤ) ^ 2 - (d 0 : ℤ) * d 1
          - (d 0 : ℤ) * d 2 - (d 1 : ℤ) * d 3 - (d 2 : ℤ) * d 3 + (d 0 : ℤ) * d 3 := by
      simp [titsForm, Fin.sum_univ_succ, sq4Arrows, sq4Rels]
      ring
    rw [e] at hq
    have h4 : (2 * (d 0 : ℤ) - d 1 - d 2 + d 3) ^ 2 + ((d 1 : ℤ) - d 2) ^ 2 + ((d 1 : ℤ) - d 3) ^ 2
        + ((d 2 : ℤ) - d 3) ^ 2 + (d 1 : ℤ) ^ 2 + (d 2 : ℤ) ^ 2 + (d 3 : ℤ) ^ 2 = 4 := by
      linear_combination 4 * hq
    have n0 : (0 : ℤ) ≤ (d 0 : ℤ) := Int.natCast_nonneg _
    have n1 : (0 : ℤ) ≤ (d 1 : ℤ) := Int.natCast_nonneg _
    have n2 : (0 : ℤ) ≤ (d 2 : ℤ) := Int.natCast_nonneg _
    have n3 : (0 : ℤ) ≤ (d 3 : ℤ) := Int.natCast_nonneg _
    clear e hq
    suffices hs : (d 0 : ℤ) ≤ 1 ∧ (d 1 : ℤ) ≤ 1 ∧ (d 2 : ℤ) ≤ 1 ∧ (d 3 : ℤ) ≤ 1 by
      obtain ⟨s0, s1, s2, s3⟩ := hs
      exact ⟨by exact_mod_cast s0, by exact_mod_cast s1, by exact_mod_cast s2, by exact_mod_cast s3⟩
    exact OMA.aux335622 _ _ _ _ n0 n1 n2 n3 h4
  · intro k _ n p hp c
    have key : ∀ m : ℕ, ∃ z : Fin (n + 1) → k,
        ∀ i : Fin (n + 1), i ≠ 0 → i.val ≤ m → c i = z i - z (p i) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ => 0, ?_⟩
        intro i hi hle
        exact absurd (Fin.ext (by simpa using hle)) hi
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        by_cases hm : m + 1 < n + 1
        · refine ⟨Function.update z ⟨m + 1, hm⟩ (c ⟨m + 1, hm⟩ + z (p ⟨m + 1, hm⟩)), ?_⟩
          intro i hi hle
          have hpi : p i ≠ ⟨m + 1, hm⟩ := by
            intro h
            have := hp i hi
            rw [h] at this
            have : m + 1 < i.val := this
            omega
          by_cases hie : i = ⟨m + 1, hm⟩
          · subst hie
            rw [Function.update_self, Function.update_of_ne hpi]
            ring
          · have : i.val ≠ m + 1 := fun h => hie (Fin.ext h)
            rw [Function.update_of_ne hie, Function.update_of_ne hpi]
            exact hz i hi (by omega)
        · refine ⟨z, ?_⟩
          intro i hi hle
          exact hz i hi (by omega)
    obtain ⟨z, hz⟩ := key n
    exact ⟨z, fun i hi => hz i hi (by omega)⟩
