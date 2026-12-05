import OMAStatements.S_mo_294162

/-!
Proof. Only the diagonal entries `i = j ≠ 0` of the adjoint symbol are nonzero, so
`scalSym H r (adjSym r) = r^4 * ∑_{i ≠ 0} (H 0 0 * H i i - H i 0 ^ 2)`.
Each summand is a `2 × 2` principal minor of the positive definite matrix `H`, hence positive:
testing `H` on `e₀` gives `H 0 0 > 0`, and testing on `v = H i 0 • e₀ - H 0 0 • eᵢ` gives
`H 0 0 * (H 0 0 * H i i - H i 0 ^ 2) > 0` (using symmetry `H 0 i = H i 0`).
Since `n + 2 ≥ 2` the index `1 ≠ 0` exists, so the sum is positive.
-/

namespace OMA.S_mo_294162

open Matrix

theorem quad_two {n : ℕ} (H : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (i : Fin (n+2)) (hi : i ≠ 0)
    (a b : ℝ) :
    star (Pi.single 0 a + Pi.single i b : Fin (n+2) → ℝ) ⬝ᵥ
      (H *ᵥ (Pi.single 0 a + Pi.single i b : Fin (n+2) → ℝ)) =
      a * a * H 0 0 + a * b * H 0 i + b * a * H i 0 + b * b * H i i := by
  have hmv : ∀ (j k : Fin (n+2)) (x : ℝ), (H *ᵥ (Pi.single j x : Fin (n+2) → ℝ)) k = H k j * x :=
    fun j k x => dotProduct_single _ _ _
  rw [star_trivial, mulVec_add, add_dotProduct, single_dotProduct,
    single_dotProduct, Pi.add_apply, Pi.add_apply, hmv, hmv, hmv, hmv]
  ring

theorem minor_pos {n : ℕ} (H : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hH : H.PosDef)
    (i : Fin (n+2)) (hi : i ≠ 0) : 0 < H 0 0 * H i i - H i 0 ^ 2 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hH
  obtain ⟨hherm, hpos⟩ := hH
  have hsym : H 0 i = H i 0 := by
    have := hherm.apply i 0
    simpa using this
  have h00 : 0 < H 0 0 := by
    have h1 : (Pi.single 0 (1:ℝ) + Pi.single i 0 : Fin (n+2) → ℝ) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [Pi.single_apply, Ne.symm hi] at this
    have := hpos h1
    rw [quad_two H i hi] at this
    linarith
  have hv : (Pi.single 0 (H i 0) + Pi.single i (-H 0 0) : Fin (n+2) → ℝ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp [Pi.single_apply, hi] at this
    linarith
  have := hpos hv
  rw [quad_two H i hi, hsym] at this
  have h2 : 0 < H 0 0 * (H 0 0 * H i i - H i 0 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right h2 h00.le

end OMA.S_mo_294162

open OMA.S_mo_294162 in
theorem OMA.solution : type_of% @OMA.S_mo_294162.main := by
  intro n H hH r hr
  have key : ∀ i : Fin (n+2), ∑ j, (r^2 * (H i 0 * H j 0 - H 0 0 * H i j)) * adjSym r i j =
      if i = 0 then 0 else r^4 * (H 0 0 * H i i - H i 0 ^ 2) := by
    intro i
    rw [Finset.sum_eq_single i]
    · by_cases h : i = 0
      · simp [adjSym, h]
      · simp [adjSym, h]; ring
    · intro j _ hj
      simp [adjSym, Ne.symm hj]
    · simp
  unfold scalSym
  simp only [key]
  have hr4 : 0 < r^4 := by positivity
  apply Finset.sum_pos'
  · intro i _
    split_ifs with h
    · exact le_rfl
    · exact (mul_pos hr4 (minor_pos H hH i h)).le
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    have h1 : (1 : Fin (n+2)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [if_neg h1]
    exact mul_pos hr4 (minor_pos H hH 1 h1)
