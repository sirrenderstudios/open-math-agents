import OMAStatements.S_mo_143298
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Proof sketch.

Write `M = flattenAB u` and `N = flattenAB v`. From `M * Mᴴ = N * Nᴴ` the column spaces agree,
since `range (N * Nᴴ) = range N` (equal ranks). Hence `N = M * W` for some matrix `W` on `C`,
that is, `v` is obtained from `u` by a linear map acting on the `C` leg. In the same way the
`AC` reductions give a matrix `V` acting on the `B` leg with `v = V_B u`.

* Agreement: maps on different legs commute. If `P_A u = Q_B u` and `P_A u = R_C u`, then
  `P_A v = W_C P_A u = W_C Q_B u = Q_B v` and `P_A v = V_B P_A u = V_B R_C u = R_C v`.
* `flattenAB (actA P t) = L P * flattenAB t` for a fixed matrix `L P`, so
  `reducedAB (actA P t) = L P * reducedAB t * (L P)ᴴ`, and similarly for `AC`.
  The branch weights are traces of these.
* Local records: projective partitions do not depend on the vector, agreement transfers, and
  `actA P u = 0` iff its `AB` reduction is zero.
* Second part: if `M * Mᴴ` is invertible and `(P ⊗ 1) M = (1 ⊗ Q) M`, then `P ⊗ 1 = 1 ⊗ Q`,
  which forces `P = c • 1` and `Q = c • 1`; idempotence gives `c = 0` or `c = 1`.
-/

open Matrix
open scoped ComplexOrder

namespace OMA.P143298

open OMA.S_mo_143298

/-- Column spaces: if `M Mᴴ = N Nᴴ` then `N = M W`. -/
theorem exists_right_factor {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℂ)
    (h : M * Mᴴ = N * Nᴴ) : ∃ W : Matrix n n ℂ, N = M * W := by
  classical
  have hle : ∀ X : Matrix m n ℂ,
      LinearMap.range (X * Xᴴ).mulVecLin ≤ LinearMap.range X.mulVecLin := by
    intro X
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have heq : ∀ X : Matrix m n ℂ,
      LinearMap.range (X * Xᴴ).mulVecLin = LinearMap.range X.mulVecLin := fun X =>
    Submodule.eq_of_le_of_finrank_eq (hle X) (Matrix.rank_self_mul_conjTranspose X)
  have hNM : LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [← heq N, ← h, heq M]
  have hcol : ∀ j : n, ∃ w : n → ℂ, M *ᵥ w = N *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨w, hw⟩ := hNM (LinearMap.mem_range_self N.mulVecLin (Pi.single j 1))
    exact ⟨w, hw⟩
  choose w hw using hcol
  refine ⟨Matrix.of fun k j => w j k, ?_⟩
  ext i j
  have := congrFun (hw j) i
  simp only [Matrix.mulVec, dotProduct] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [this]
  simp [Pi.single_apply]

/-- Linear map acting on the third leg. -/
def mulC {A B C : Type*} [Fintype C] (W : Matrix C C ℂ) (t : Tensor A B C) : Tensor A B C :=
  fun a b c => ∑ k, t a b k * W k c

/-- Linear map acting on the second leg. -/
def mulB {A B C : Type*} [Fintype B] (V : Matrix B B ℂ) (t : Tensor A B C) : Tensor A B C :=
  fun a b c => ∑ k, t a k c * V k b

theorem actA_mulC {A B C : Type*} [Fintype A] [Fintype C] (P : Matrix A A ℂ)
    (W : Matrix C C ℂ) (t : Tensor A B C) : actA P (mulC W t) = mulC W (actA P t) := by
  funext i b c
  simp only [actA, mulC, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actB_mulC {A B C : Type*} [Fintype B] [Fintype C] (Q : Matrix B B ℂ)
    (W : Matrix C C ℂ) (t : Tensor A B C) : actB Q (mulC W t) = mulC W (actB Q t) := by
  funext a i c
  simp only [actB, mulC, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actA_mulB {A B C : Type*} [Fintype A] [Fintype B] (P : Matrix A A ℂ)
    (V : Matrix B B ℂ) (t : Tensor A B C) : actA P (mulB V t) = mulB V (actA P t) := by
  funext i b c
  simp only [actA, mulB, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem actC_mulB {A B C : Type*} [Fintype B] [Fintype C] (R : Matrix C C ℂ)
    (V : Matrix B B ℂ) (t : Tensor A B C) : actC R (mulB V t) = mulB V (actC R t) := by
  funext a b i
  simp only [actC, mulB, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_mulC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (u v : Tensor A B C)
    (h : reducedAB u = reducedAB v) : ∃ W : Matrix C C ℂ, v = mulC W u := by
  obtain ⟨W, hW⟩ := exists_right_factor (flattenAB u) (flattenAB v) h
  refine ⟨W, ?_⟩
  funext a b c
  have := congrFun (congrFun hW (a, b)) c
  simpa [flattenAB, Matrix.mul_apply, mulC] using this

theorem eq_mulB {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (u v : Tensor A B C)
    (h : reducedAC u = reducedAC v) : ∃ V : Matrix B B ℂ, v = mulB V u := by
  obtain ⟨V, hV⟩ := exists_right_factor (flattenAC u) (flattenAC v) h
  refine ⟨V, ?_⟩
  funext a b c
  have := congrFun (congrFun hV (a, c)) b
  simpa [flattenAC, Matrix.mul_apply, mulB] using this

theorem agrees_of {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (u v : Tensor A B C)
    (hAB : reducedAB u = reducedAB v) (hAC : reducedAC u = reducedAC v)
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) :
    Agrees u P Q R → Agrees v P Q R := by
  rintro ⟨h1, h2⟩
  obtain ⟨W, hW⟩ := eq_mulC u v hAB
  obtain ⟨V, hV⟩ := eq_mulB u v hAC
  constructor
  · rw [hW, actA_mulC, actB_mulC, h1]
  · rw [hV, actA_mulB, actC_mulB, h2]

/-- The matrix of `P ⊗ 1` on `A × D`. -/
def LA {A D : Type*} [DecidableEq D] (P : Matrix A A ℂ) : Matrix (A × D) (A × D) ℂ :=
  Matrix.of fun p q => P p.1 q.1 * (if p.2 = q.2 then 1 else 0)

/-- The matrix of `1 ⊗ Q` on `A × B`. -/
def LB {A B : Type*} [DecidableEq A] (Q : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) * Q p.2 q.2

theorem flattenAB_actA {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (P : Matrix A A ℂ) (t : Tensor A B C) :
    flattenAB (actA P t) = LA P * flattenAB t := by
  ext p c
  simp only [flattenAB, actA, LA, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite, ite_mul]

theorem flattenAC_actA {A B C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (P : Matrix A A ℂ) (t : Tensor A B C) :
    flattenAC (actA P t) = LA P * flattenAC t := by
  ext p b
  simp only [flattenAC, actA, LA, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite, ite_mul]

theorem flattenAB_actB {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Q : Matrix B B ℂ) (t : Tensor A B C) :
    flattenAB (actB Q t) = LB Q * flattenAB t := by
  ext p c
  simp only [flattenAB, actB, LB, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

theorem reducedAB_actA {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    (P : Matrix A A ℂ) (t : Tensor A B C) :
    reducedAB (actA P t) = LA P * reducedAB t * (LA P)ᴴ := by
  simp only [reducedAB, flattenAB_actA, conjTranspose_mul, Matrix.mul_assoc]

theorem reducedAC_actA {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (P : Matrix A A ℂ) (t : Tensor A B C) :
    reducedAC (actA P t) = LA P * reducedAC t * (LA P)ᴴ := by
  simp only [reducedAC, flattenAC_actA, conjTranspose_mul, Matrix.mul_assoc]

theorem eq_zero_iff_reducedAB {A B C : Type*} [Fintype B] [Fintype C] (t : Tensor A B C) :
    t = 0 ↔ reducedAB t = 0 := by
  rw [reducedAB, Matrix.self_mul_conjTranspose_eq_zero]
  constructor
  · rintro rfl
    rfl
  · intro h
    funext a b c
    exact congrFun (congrFun h (a, b)) c

end OMA.P143298

open OMA.S_mo_143298 OMA.P143298

theorem OMA.solution : type_of% @OMA.S_mo_143298.main := by
  refine ⟨?_, ?_⟩
  · intro A B C _ _ _ _ _ _ u v hAB hAC
    have hPAB : ∀ P : Matrix A A ℂ, reducedAB (actA P u) = reducedAB (actA P v) := by
      intro P
      rw [reducedAB_actA, reducedAB_actA, hAB]
    have hPAC : ∀ P : Matrix A A ℂ, reducedAC (actA P u) = reducedAC (actA P v) := by
      intro P
      rw [reducedAC_actA, reducedAC_actA, hAC]
    have hag : ∀ P Q R, Agrees u P Q R ↔ Agrees v P Q R := fun P Q R =>
      ⟨agrees_of u v hAB hAC P Q R, agrees_of v u hAB.symm hAC.symm P Q R⟩
    refine ⟨hag, fun P => ⟨hPAB P, hPAC P, ?_⟩, ?_⟩
    · simp only [branchWeight, hPAB P]
    · intro K _ P Q R
      have hne : ∀ k, actA (P k) u ≠ 0 ↔ actA (P k) v ≠ 0 := by
        intro k
        rw [Ne, Ne, eq_zero_iff_reducedAB, eq_zero_iff_reducedAB, hPAB]
      unfold LocalRecords
      simp only [hag, hne]
  · intro A B C _ _ _ _ _ _ _ u hU P Q hPQ hPP
    have hM : LA (D := B) P * flattenAB u = LB Q * flattenAB u := by
      rw [← flattenAB_actA, ← flattenAB_actB, hPQ]
    have hL : LA (D := B) P = LB Q := by
      have h2 : LA (D := B) P * reducedAB u = LB Q * reducedAB u := by
        simp only [reducedAB, ← Matrix.mul_assoc, hM]
      exact hU.mul_right_cancel h2
    have hent : ∀ i j b b', P i j * (if b = b' then 1 else 0) =
        (if i = j then 1 else 0) * Q b b' := by
      intro i j b b'
      have := congrFun (congrFun hL (i, b)) (j, b')
      simpa [LA, LB] using this
    obtain ⟨a0⟩ := ‹Nonempty A›
    obtain ⟨b0⟩ := ‹Nonempty B›
    set c := P a0 a0 with hc
    have hPd : ∀ i j, P i j = if i = j then c else 0 := by
      intro i j
      have h1 := hent i j b0 b0
      have h2 := hent i i b0 b0
      have h3 := hent a0 a0 b0 b0
      split_ifs with hij
      · subst hij
        simp at h2 h3
        rw [h2, ← h3]
      · simpa [hij] using h1
    have hQd : ∀ b b', Q b b' = if b = b' then c else 0 := by
      intro b b'
      have h1 := hent a0 a0 b b'
      have h3 := hent a0 a0 b b
      split_ifs with hbb
      · subst hbb
        simp at h3
        rw [← h3]
      · simpa [hbb] using h1.symm
    have hPc : P = c • (1 : Matrix A A ℂ) := by
      ext i j
      rw [hPd, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hQc : Q = c • (1 : Matrix B B ℂ) := by
      ext i j
      rw [hQd, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    have hcc : c * c = c := by
      have := congrFun (congrFun hPP a0) a0
      rw [hPc] at this
      simpa [Matrix.smul_apply, Matrix.one_apply, smul_smul] using this
    have : c = 0 ∨ c = 1 := by
      have h' : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
      rcases mul_eq_zero.mp h' with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases this with h | h
    · left
      rw [hPc, hQc, h]
      simp
    · right
      rw [hPc, hQc, h]
      simp
