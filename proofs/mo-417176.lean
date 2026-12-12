-- Upstream: statements/mo-417176.lean (declaration OMA.S_mo_417176.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_417176
import Mathlib

namespace OMA.S_mo_417176

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sb_star {A : Matrix ι ι ℂ} (h : A.conjTranspose = -A) (i j : ι) : star (A j i) = -A i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.conjTranspose_apply] using this

theorem sb_su_sub : IsRealLieSubalgebraSu (IsSu (ι := ι)) := by
  refine ⟨fun A h => h, ⟨by simp, by simp⟩, fun A B hA hB => ⟨?_, ?_⟩, fun r A hA => ⟨?_, ?_⟩,
    fun A B hA hB => ⟨?_, ?_⟩⟩
  · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
  · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  · rw [Matrix.conjTranspose_smul, hA.1]; simp
  · rw [Matrix.trace_smul, hA.2, smul_zero]
  · rw [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub]
  · rw [matComm, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

theorem sb_diag {A : Matrix ι ι ℂ} (hA : IsCartanSu A) : A = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · rw [Matrix.diagonal_apply_ne _ h, hA.2 i j h]

theorem sb_cartan_comm (A B : Matrix ι ι ℂ) (hA : IsCartanSu A) (hB : IsCartanSu B) : matComm A B = 0 := by
  rw [matComm, sb_diag hA, sb_diag hB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm, sub_self]

theorem sb_part1 : IsRealLieSubalgebraSu (IsSu (ι := ι)) ∧
      IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) ∧
      (∀ A B : Matrix ι ι ℂ, IsCartanSu A → IsCartanSu B → matComm A B = 0) ∧
      (∀ B : Matrix ι ι ℂ, IsSu B → (∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) → IsCartanSu B) ∧
      IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  have S := (sb_su_sub (ι := ι))
  refine ⟨S, ⟨fun A h => h.1, ⟨S.2.1, fun i j _ => rfl⟩,
    fun A B hA hB => ⟨S.2.2.1 A B hA.1 hB.1, fun i j h => by simp [hA.2 i j h, hB.2 i j h]⟩,
    fun r A hA => ⟨S.2.2.2.1 r A hA.1, fun i j h => by simp [hA.2 i j h]⟩,
    fun A B hA hB => ⟨S.2.2.2.2 A B hA.1 hB.1, fun i j h => by
      rw [sb_cartan_comm A B hA hB]; rfl⟩⟩, sb_cartan_comm, ?_, ?_⟩
  · intro B hB hc
    refine ⟨hB, fun i j hij => ?_⟩
    let v : ι → ℂ := fun k => if k = i then Complex.I else if k = j then -Complex.I else 0
    have hv : IsCartanSu (Matrix.diagonal v) := by
      refine ⟨⟨?_, ?_⟩, fun a b h => Matrix.diagonal_apply_ne _ h⟩
      · rw [Matrix.diagonal_conjTranspose]
        ext a b
        by_cases h : a = b
        · subst h
          simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Pi.star_apply, v]
          split_ifs <;> simp [Complex.conj_I]
        · simp [Matrix.diagonal_apply_ne _ h]
      · rw [Matrix.trace_diagonal]
        have : v = fun k => (if k = i then Complex.I else 0) + (if k = j then -Complex.I else 0) := by
          funext k
          simp only [v]
          split_ifs with h1 h2 <;> simp_all
        rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
    have := congrFun (congrFun (hc _ hv) i) j
    simp [matComm, Matrix.diagonal_mul, Matrix.mul_diagonal, v, hij, Ne.symm hij] at this
    have key : (2 * Complex.I) * B i j = 0 := by
      first
        | linear_combination this
        | linear_combination (2 * Complex.I) * this
        | linear_combination (-(2 * Complex.I)) * this
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h (by simp [Complex.I_ne_zero])
    · exact h
  · have hso : ∀ A : Matrix ι ι ℂ, IsSo A → IsSu A := by
      intro A hA
      have hT : ∀ i j, A j i = -A i j := fun i j => by
        have := congrFun (congrFun hA.1 i) j
        simpa using this
      refine ⟨?_, ?_⟩
      · ext i j
        rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
          Complex.conj_eq_iff_im.2 (hA.2 j i), hT]
      · rw [Matrix.trace]
        apply Finset.sum_eq_zero
        intro i _
        have := hT i i
        simp only [Matrix.diag_apply]
        linear_combination this / 2
    refine ⟨hso, ⟨by simp, fun i j => by simp⟩, fun A B hA hB => ⟨?_, fun i j => ?_⟩,
      fun r A hA => ⟨?_, fun i j => ?_⟩, fun A B hA hB => ⟨?_, fun i j => ?_⟩⟩
    · rw [Matrix.transpose_add, hA.1, hB.1, neg_add]
    · simp [hA.2 i j, hB.2 i j]
    · rw [Matrix.transpose_smul, hA.1, smul_neg]
    · simp [hA.2 i j]
    · rw [matComm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        hA.1, hB.1, neg_mul_neg, neg_mul_neg, neg_sub]
    · simp [matComm, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, hA.2, hB.2]
end

theorem sb_entries (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsSu M) :
    ∃ p u v : ℝ, M = !![⟨0, p⟩, ⟨u, v⟩; ⟨-u, v⟩, ⟨0, -p⟩] := by
  have h00 := sb_star hM.1 0 0
  have h10 := sb_star hM.1 1 0
  have h11 := sb_star hM.1 1 1
  have ht := hM.2
  rw [Matrix.trace_fin_two] at ht
  have a1 := congrArg Complex.re h00
  have a2 := congrArg Complex.re h10
  have a3 := congrArg Complex.im h10
  have a4 := congrArg Complex.re h11
  have a5 := congrArg Complex.re ht
  have a6 := congrArg Complex.im ht
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at a1 a2 a3 a4 a5 a6
  refine ⟨(M 0 0).im, (M 0 1).re, (M 0 1).im, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

theorem sb_su2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsSu A) (hB : IsSu B)
    (hind : ∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0) (r s : ℝ)
    (hC : matComm A B = (r : ℂ) • A + (s : ℂ) • B) : False := by
  obtain ⟨p, u, v, rfl⟩ := sb_entries A hA
  obtain ⟨q, x, y, rfl⟩ := sb_entries B hB
  have e1' := congrArg Complex.im (congrFun (congrFun hC 0) 0)
  have e2' := congrArg Complex.re (congrFun (congrFun hC 0) 1)
  have e3' := congrArg Complex.im (congrFun (congrFun hC 0) 1)
  simp [matComm, Matrix.mul_apply, Fin.sum_univ_two] at e1' e2' e3'
  have e1 : r * p + s * q = 2 * (u * y - v * x) := by linarith
  have e2 : r * u + s * x = 2 * (q * v - p * y) := by linarith
  have e3 : r * v + s * y = 2 * (p * x - q * u) := by linarith
  have hn : (u * y - v * x) ^ 2 + (v * q - p * y) ^ 2 + (p * x - u * q) ^ 2 = 0 := by
    linear_combination (-(u * y - v * x) / 2) * e1 + (-(v * q - p * y) / 2) * e2 +
      (-(p * x - u * q) / 2) * e3
  have sq0 : ∀ t : ℝ, t ^ 2 = 0 → t = 0 := fun t h => pow_eq_zero_iff (by norm_num) |>.1 h
  have h1 : u * y - v * x = 0 := sq0 _ (by nlinarith [sq_nonneg (u * y - v * x), sq_nonneg (v * q - p * y), sq_nonneg (p * x - u * q)])
  have h2 : v * q - p * y = 0 := sq0 _ (by nlinarith [sq_nonneg (u * y - v * x), sq_nonneg (v * q - p * y), sq_nonneg (p * x - u * q)])
  have h3 : p * x - u * q = 0 := sq0 _ (by nlinarith [sq_nonneg (u * y - v * x), sq_nonneg (v * q - p * y), sq_nonneg (p * x - u * q)])
  by_cases ha : p ^ 2 + u ^ 2 + v ^ 2 = 0
  · have hp : p = 0 := sq0 _ (by nlinarith [sq_nonneg p, sq_nonneg u, sq_nonneg v])
    have hu : u = 0 := sq0 _ (by nlinarith [sq_nonneg p, sq_nonneg u, sq_nonneg v])
    have hv : v = 0 := sq0 _ (by nlinarith [sq_nonneg p, sq_nonneg u, sq_nonneg v])
    subst hp hu hv
    have := hind 1 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff])
    norm_num at this
  · have k1 : (p * q + u * x + v * y) * p - (p ^ 2 + u ^ 2 + v ^ 2) * q = 0 := by
      linear_combination u * h3 - v * h2
    have k2 : (p * q + u * x + v * y) * u - (p ^ 2 + u ^ 2 + v ^ 2) * x = 0 := by
      linear_combination (-p) * h3 + v * h1
    have k3 : (p * q + u * x + v * y) * v - (p ^ 2 + u ^ 2 + v ^ 2) * y = 0 := by
      linear_combination p * h2 - u * h1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = p * q + u * x + v * y := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = -(p ^ 2 + u ^ 2 + v ^ 2) := ⟨_, rfl⟩
    have m1 : R * p + S * q = 0 := by rw [hR, hS]; linarith [k1]
    have m2 : R * u + S * x = 0 := by rw [hR, hS]; linarith [k2]
    have m3 : R * v + S * y = 0 := by rw [hR, hS]; linarith [k3]
    have := hind R S (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> (try constructor) <;> linarith)
    exact ha (by linarith [this.2])

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sb_kL_sub (P Q : Matrix ι ι ℂ) : kronLeft (κ := κ) (P - Q) = kronLeft P - kronLeft Q := by
  ext a b; simp [kronLeft, sub_mul]
theorem sb_kR_sub (P Q : Matrix κ κ ℂ) : kronRight (ι := ι) (P - Q) = kronRight P - kronRight Q := by
  ext a b; simp [kronRight, mul_sub]
theorem sb_kL_mul (P Q : Matrix ι ι ℂ) : kronLeft (κ := κ) P * kronLeft Q = kronLeft (P * Q) := by
  simp only [kronLeft, ← Matrix.mul_kronecker_mul, mul_one]
theorem sb_kR_mul (P Q : Matrix κ κ ℂ) : kronRight (ι := ι) P * kronRight Q = kronRight (P * Q) := by
  simp only [kronRight, ← Matrix.mul_kronecker_mul, mul_one]
theorem sb_kLR (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) :
    kronLeft P * kronRight Q = Matrix.kroneckerMap (· * ·) P Q := by
  simp only [kronLeft, kronRight, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
theorem sb_kRL (P : Matrix ι ι ℂ) (Q : Matrix κ κ ℂ) :
    kronRight Q * kronLeft P = Matrix.kroneckerMap (· * ·) P Q := by
  simp only [kronLeft, kronRight, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

theorem sb_kL_su (A : Matrix ι ι ℂ) (hA : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, k⟩ ⟨j, l⟩
    have := sb_star hA.1 i j
    simp only [kronLeft, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply,
      Matrix.one_apply, star_mul']
    rw [this]
    by_cases h : k = l
    · subst h; simp
    · simp [h, Ne.symm h]
  · show (Matrix.kroneckerMap (· * ·) A (1 : Matrix κ κ ℂ)).trace = 0
    rw [Matrix.trace_kronecker, hA.2, zero_mul]

theorem sb_kR_su (B : Matrix κ κ ℂ) (hB : IsSu B) : IsSu (kronRight (ι := ι) B) := by
  refine ⟨?_, ?_⟩
  · ext ⟨i, k⟩ ⟨j, l⟩
    have := sb_star hB.1 k l
    simp only [kronRight, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply,
      Matrix.one_apply, star_mul']
    rw [this]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · show (Matrix.kroneckerMap (· * ·) (1 : Matrix ι ι ℂ) B).trace = 0
    rw [Matrix.trace_kronecker, hB.2, mul_zero]

theorem sb_part3 [Nonempty ι] [Nonempty κ] :
      (∀ A : Matrix ι ι ℂ, IsSu A → IsSu (kronLeft (κ := κ) A)) ∧
      (∀ B : Matrix κ κ ℂ, IsSu B → IsSu (kronRight (ι := ι) B)) ∧
      (∀ A₁ A₂ : Matrix ι ι ℂ, kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂)) ∧
      (∀ B₁ B₂ : Matrix κ κ ℂ, kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂)) ∧
      Function.Injective (kronLeft (ι := ι) (κ := κ)) ∧
      Function.Injective (kronRight (ι := ι) (κ := κ)) ∧
      (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), matComm (kronLeft A) (kronRight B) = 0) ∧
      (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A → IsSu B → kronLeft A = kronRight B → A = 0 ∧ B = 0) ∧
      IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
        ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨k0⟩ := ‹Nonempty κ›
  have S := sb_su_sub (ι := ι × κ)
  refine ⟨sb_kL_su, sb_kR_su, fun A₁ A₂ => ?_, fun B₁ B₂ => ?_, fun A A' h => ?_, fun B B' h => ?_,
    fun A B => ?_, fun A B hA hB h => ?_, ?_⟩
  · rw [matComm, matComm, sb_kL_sub, sb_kL_mul, sb_kL_mul]
  · rw [matComm, matComm, sb_kR_sub, sb_kR_mul, sb_kR_mul]
  · ext i j
    have := congrFun (congrFun h (i, k0)) (j, k0)
    simpa [kronLeft] using this
  · ext k l
    have := congrFun (congrFun h (i0, k)) (i0, l)
    simpa [kronRight] using this
  · rw [matComm, sb_kLR, sb_kRL, sub_self]
  · have hc : ∀ i k, A i i = B k k := fun i k => by
      have := congrFun (congrFun h (i, k)) (i, k)
      simpa [kronLeft, kronRight] using this
    have hB0 : B k0 k0 = 0 := by
      have ht := hA.2
      rw [Matrix.trace] at ht
      simp only [Matrix.diag_apply, hc _ k0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
      rcases mul_eq_zero.1 ht with h' | h'
      · exact absurd h' (by simp)
      · exact h'
    refine ⟨?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij; rw [hc i k0, hB0]; rfl
      · have := congrFun (congrFun h (i, k0)) (j, k0)
        simpa [kronLeft, kronRight, hij] using this
    · ext k l
      by_cases hkl : k = l
      · subst hkl; rw [← hc i0 k, hc i0 k0, hB0]; rfl
      · have := congrFun (congrFun h (i0, k)) (i0, l)
        simp [kronLeft, kronRight, hkl] at this
        exact this.symm
  · refine ⟨?_, ⟨0, 0, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_⟩, ?_, ?_, ?_⟩
    · rintro M ⟨A, B, hA, hB, rfl⟩
      exact S.2.2.1 _ _ (sb_kL_su A hA) (sb_kR_su B hB)
    · ext a b; simp [kronLeft, kronRight]
    · rintro M M' ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
      refine ⟨A + A', B + B', (sb_su_sub).2.2.1 _ _ hA hA', (sb_su_sub).2.2.1 _ _ hB hB', ?_⟩
      ext a b; simp [kronLeft, kronRight, add_mul, mul_add]; ring
    · rintro r M ⟨A, B, hA, hB, rfl⟩
      refine ⟨(r : ℂ) • A, (r : ℂ) • B, (sb_su_sub).2.2.2.1 _ _ hA, (sb_su_sub).2.2.2.1 _ _ hB, ?_⟩
      ext a b; simp [kronLeft, kronRight]; ring
    · rintro M M' ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
      refine ⟨matComm A A', matComm B B', (sb_su_sub).2.2.2.2 _ _ hA hA',
        (sb_su_sub).2.2.2.2 _ _ hB hB', ?_⟩
      rw [matComm, matComm, matComm, sb_kL_sub, sb_kR_sub]
      simp only [mul_add, add_mul, sb_kL_mul, sb_kR_mul, sb_kLR, sb_kRL]
      abel
end

theorem sb_main : type_of% @main := by
  refine ⟨fun ι _ _ => sb_part1, fun A B hA hB hind r s hC => sb_su2 A B hA hB hind r s hC,
    fun ι κ _ _ _ _ _ _ => sb_part3⟩

end OMA.S_mo_417176

theorem OMA.solution : type_of% @OMA.S_mo_417176.main := OMA.S_mo_417176.sb_main
