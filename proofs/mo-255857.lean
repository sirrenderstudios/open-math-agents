import OMAStatements.S_mo_255857

/-!
Left inverse of a symbol in the formal Weyl calculus (MathOverflow 255857).

Write `u = 1/a`, `T = stepOp a u` and `s = seed u`. The map `T` is additive and strictly raises
degree: `(T t) n` only depends on `t m` for `m < n`, so `(T^[r] s) n = 0` whenever `n < r`.
Hence for `c = coeffs a u N = ∑_{r ≤ N} T^[r] s` we get `c + T^[N+1] s = s + T c`, so for
`n ≤ N` the recursion `c n = s n - u * ∑_{k=1}^{n} moyal k a (c (n-k))` holds.
Multiplying by `a` (the `k = 0` Moyal term is plain multiplication) and using `a * u = 1`, the
terms with `k ≥ 1` cancel and `∑_{k=0}^{n} moyal k a (c (n-k)) = a * s n = seed 1 n`.
-/

namespace OMA.S_mo_255857.Proof
open OMA.S_mo_255857

variable {d : ℕ}

theorem step_add (a u : Sym d) (s t : ℕ → Sym d) :
    stepOp a u (s + t) = stepOp a u s + stepOp a u t := by
  funext n
  simp only [stepOp, Pi.add_apply, map_add, Finset.sum_add_distrib, neg_add]

theorem step_zero (a u : Sym d) : stepOp a u 0 = 0 := by
  funext n
  simp [stepOp]

noncomputable def L (a u : Sym d) : (ℕ → Sym d) →+ (ℕ → Sym d) where
  toFun := stepOp a u
  map_zero' := step_zero a u
  map_add' := step_add a u

theorem iter_low (a u : Sym d) (s : ℕ → Sym d) :
    ∀ r n, n < r → ((stepOp a u)^[r] s) n = 0 := by
  intro r
  induction r with
  | zero => intro n h; omega
  | succ r ih =>
    intro n hn
    rw [Function.iterate_succ_apply']
    simp only [stepOp]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ih (n - 1 - j) (by omega), map_zero]

theorem coeffs_rec (a u : Sym d) (N n : ℕ) (hn : n ≤ N) :
    coeffs a u N n = seed u n + stepOp a u (coeffs a u N) n := by
  have h1 : stepOp a u (coeffs a u N) =
      ∑ r ∈ Finset.range (N+1), (stepOp a u)^[r+1] (seed u) := by
    have : stepOp a u (coeffs a u N) = L a u (coeffs a u N) := rfl
    rw [this, coeffs, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Function.iterate_succ_apply']
    rfl
  have e1 : ∑ r ∈ Finset.range (N+1+1), (stepOp a u)^[r] (seed u) =
      ∑ r ∈ Finset.range (N+1), (stepOp a u)^[r] (seed u) + (stepOp a u)^[N+1] (seed u) :=
    Finset.sum_range_succ _ _
  have e2 : ∑ r ∈ Finset.range (N+1+1), (stepOp a u)^[r] (seed u) =
      ∑ r ∈ Finset.range (N+1), (stepOp a u)^[r+1] (seed u) + (stepOp a u)^[0] (seed u) :=
    Finset.sum_range_succ' _ _
  have key : coeffs a u N + (stepOp a u)^[N+1] (seed u) =
      seed u + stepOp a u (coeffs a u N) := by
    rw [h1, coeffs, ← e1, e2]
    exact add_comm _ _
  have := congrFun key n
  simp only [Pi.add_apply] at this
  rw [iter_low a u _ (N+1) n (by omega), add_zero] at this
  exact this

theorem moyal_zero (a : Sym d) : moyal 0 a = times a := rfl

end OMA.S_mo_255857.Proof

open OMA.S_mo_255857 OMA.S_mo_255857.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_255857.main := by
  intro d _ a ha N n hn
  have hau : ∀ x : Sym d, times a (times (recip a ha) x) = x := by
    intro x
    apply Subtype.ext
    funext z
    show a.val z * ((a.val z)⁻¹ * x.val z) = x.val z
    rw [← mul_assoc, mul_inv_cancel₀ (ha z), one_mul]
  have hseed : times a (seed (recip a ha) n) = seed (constSym 1) n := by
    by_cases h : n = 0
    · subst h
      simp only [seed, ↓reduceIte]
      apply Subtype.ext
      funext z
      show a.val z * (a.val z)⁻¹ = 1
      exact mul_inv_cancel₀ (ha z)
    · simp [seed, h]
  rw [Finset.sum_range_succ', Nat.sub_zero, moyal_zero, coeffs_rec a _ N n hn, map_add, hseed]
  simp only [stepOp, map_neg, hau]
  have hc : ∀ j ∈ Finset.range n, (moyal (j+1) a) (coeffs a (recip a ha) N (n - (j+1))) =
      moyal (j+1) a (coeffs a (recip a ha) N (n - 1 - j)) := by
    intro j _
    rw [show n - (j+1) = n - 1 - j by omega]
  rw [Finset.sum_congr rfl hc]
  abel
