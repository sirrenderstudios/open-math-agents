-- Upstream: statements/mo-406742.lean (declaration OMA.S_mo_406742.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_406742
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib

namespace OMA.S_mo_406742

open Matrix

theorem mulE {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (M * skewBasis a b) i j = (if j = b then M i a else 0) - (if j = a then M i b else 0) := by
  simp only [Matrix.mul_apply, skewBasis, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]

theorem Emul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b i j : Fin m) :
    (skewBasis a b * M) i j = (if i = a then M b j else 0) - (if i = b then M a j else 0) := by
  simp only [Matrix.mul_apply, skewBasis, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]

theorem trE {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (a b : Fin m) :
    (skewBasis a b * M).trace = M b a - M a b := by
  simp [Matrix.trace, Emul, Finset.sum_sub_distrib]

theorem skew_diag {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X) (i : Fin m) : X i i = 0 := by
  have := congrFun (congrFun hX i) i
  simp [Matrix.transpose_apply] at this
  linarith

theorem skew_ap {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X) (i j : Fin m) : X j i = - X i j := by
  have := congrFun (congrFun hX i) j
  simpa [Matrix.transpose_apply] using this

theorem mEm {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) (a b : Fin m) :
    (X * skewBasis a b * Y) a b = X a a * Y b b - X a b * Y a b := by
  rw [Matrix.mul_apply]
  simp only [mulE, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

theorem entry {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℚ) (hX : isSkew X) (hY : isSkew Y)
    (a b : Fin m) (hab : a ≠ b) :
    (lieBracket X (lieBracket Y (skewBasis a b))) a b =
      (X * Y) a a + (X * Y) b b + 2 * (X a b * Y a b) := by
  have e : lieBracket X (lieBracket Y (skewBasis a b)) =
      X * Y * skewBasis a b - (X * skewBasis a b) * Y - (Y * skewBasis a b) * X + skewBasis a b * (Y * X) := by
    simp only [lieBracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [e]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  rw [mulE, Emul, mEm, mEm]
  simp [Ne.symm hab, hab]
  have h1 : (Y * X) b b = (X * Y) b b := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [skew_ap hX c b, skew_ap hY b c]; ring
  rw [h1]
  simp only [skew_diag hX, skew_diag hY]
  ring


theorem halfsum {m : ℕ} (G : Fin m → Fin m → ℚ) (hG : ∀ a b, G a b = G b a) :
    2 * (∑ a, ∑ b, if a < b then G a b else 0) = (∑ a, ∑ b, G a b) - ∑ a, G a a := by
  have split : ∀ a b, G a b = (if a < b then G a b else 0) + (if b < a then G a b else 0) +
      (if a = b then G a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · subst h; simp
    · simp [h, not_lt.mpr h.le, h.ne']
  have e2 : (∑ a, ∑ b, if b < a then G a b else 0) = ∑ a, ∑ b, if a < b then G a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hG]
  have e3 : (∑ a, ∑ b, if a = b then G a b else 0) = ∑ a, G a a := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp
  conv_rhs => rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => split a b))]
  simp only [Finset.sum_add_distrib]
  rw [e2, e3]
  ring

theorem part4 : ∀ (m : ℕ) (X Y : Matrix (Fin m) (Fin m) ℚ),
      isSkew X → isSkew Y → soAdTraceForm X Y = ((m : ℚ) - 2) * soTraceForm X Y := by
  intro m X Y hX hY
  let G : Fin m → Fin m → ℚ := fun a b => (X * Y) a a + (X * Y) b b + 2 * (X a b * Y a b)
  have hS : (∑ a : Fin m, ∑ b : Fin m,
      if a < b then (lieBracket X (lieBracket Y (skewBasis a b))) a b else 0) =
      ∑ a, ∑ b, if a < b then G a b else 0 := by
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs with h
    · exact entry X Y hX hY a b h.ne
    · rfl
  have h2 := halfsum G (fun a b => by simp only [G]; rw [skew_ap hX a b, skew_ap hY a b]; ring)
  have hxy : (∑ a : Fin m, ∑ b : Fin m, X a b * Y a b) = -(X * Y).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [skew_ap hY a b]; ring
  have hall : (∑ a, ∑ b, G a b) = 2 * (m : ℚ) * (X * Y).trace - 2 * (X * Y).trace := by
    simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum, hxy]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag]
    ring
  have hdiag : (∑ a, G a a) = 2 * (X * Y).trace := by
    simp only [G, skew_diag hX, zero_mul, mul_zero, add_zero, Finset.sum_add_distrib]
    simp only [Matrix.trace, Matrix.diag]
    ring
  unfold soAdTraceForm soTraceForm
  rw [hS]
  rw [hall, hdiag] at h2
  linear_combination (-1 / 4 : ℚ) * h2


theorem tr_sq_skew {m : ℕ} {X : Matrix (Fin m) (Fin m) ℚ} (hX : isSkew X) :
    (X * X).trace = - ∑ a, ∑ b, X a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [skew_ap hX a b]; ring

theorem skewBasis_skew {m : ℕ} (a b : Fin m) : (skewBasis a b).transpose = -skewBasis a b := by
  ext i j
  simp only [Matrix.transpose_apply, skewBasis, Matrix.of_apply, Matrix.neg_apply, neg_sub]
  congr 1 <;> simp only [and_comm]

theorem coroot_skew (m : ℕ) (hm : 4 ≤ m) : isSkew (soCoroot m hm) := by
  unfold isSkew soCoroot
  rw [Matrix.transpose_sub, skewBasis_skew, skewBasis_skew]
  abel

theorem coroot_val (m : ℕ) (hm : 4 ≤ m) : soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 := by
  unfold soTraceForm soCoroot
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, trE]
  simp [skewBasis, Fin.ext_iff]
  norm_num

theorem part3 : ∀ (m : ℕ) (hm : 4 ≤ m),
      (∀ X Y : Matrix (Fin m) (Fin m) ℚ, soTraceForm X Y = soTraceForm Y X) ∧
      (∀ X Y Z : Matrix (Fin m) (Fin m) ℚ,
        soTraceForm (lieBracket Z X) Y + soTraceForm X (lieBracket Z Y) = 0) ∧
      (∀ X : Matrix (Fin m) (Fin m) ℚ, isSkew X → X ≠ 0 → 0 < soTraceForm X X) ∧
      isSkew (soCoroot m hm) ∧
      soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 ∧
      (∀ (α : ℚ), 0 < α → (∃ k : ℤ, α * soTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * k) →
        1 ≤ α) := by
  intro m hm
  refine ⟨fun X Y => by unfold soTraceForm; rw [Matrix.trace_mul_comm], fun X Y Z => ?_,
    fun X hX hne => ?_, coroot_skew m hm, coroot_val m hm, fun α hα ⟨k, hk⟩ => ?_⟩
  · unfold soTraceForm lieBracket
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    have c : (Z * X * Y).trace = (X * (Y * Z)).trace := by
      rw [Matrix.mul_assoc Z, Matrix.trace_mul_comm Z, Matrix.mul_assoc]
    have c2 : (X * Z * Y).trace = (X * (Z * Y)).trace := by rw [Matrix.mul_assoc]
    rw [c, c2]; ring
  · unfold soTraceForm
    rw [tr_sq_skew hX]
    obtain ⟨a, b, hab⟩ : ∃ a b, X a b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (Matrix.ext hc)
    have h1 : X a b ^ 2 ≤ ∑ b', X a b' ^ 2 :=
      Finset.single_le_sum (f := fun b' => X a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b', X a b' ^ 2) ≤ ∑ a', ∑ b', X a' b' ^ 2 :=
      Finset.single_le_sum (f := fun a' => ∑ b', X a' b' ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ a)
    have h3 : 0 < X a b ^ 2 := by positivity
    linarith
  · rw [coroot_val] at hk
    have e : α = k := by linarith
    rw [e] at hα ⊢
    have : (0 : ℤ) < k := by exact_mod_cast hα
    exact_mod_cast this

theorem part5 : ∀ (m : ℕ) (hm : 4 ≤ m),
      soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) ∧
      soAdTraceForm (soCoroot m hm) (soCoroot m hm) ≠ 2 := by
  intro m hm
  have e : soAdTraceForm (soCoroot m hm) (soCoroot m hm) = 2 * ((m : ℚ) - 2) := by
    rw [part4 m _ _ (coroot_skew m hm) (coroot_skew m hm), coroot_val]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have : (4 : ℚ) ≤ m := by exact_mod_cast hm
  intro h; linarith

theorem part6 : ∀ (n : ℕ) (hn : 2 ≤ n),
      (slCoroot n hn).trace = 0 ∧
      slTraceForm (slCoroot n hn) (slCoroot n hn) = 1 ∧
      (1 / 2 : ℚ) *
        (Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn) *
          Matrix.fromBlocks (slCoroot n hn) 0 0 (slCoroot n hn)).trace = 2 := by
  intro n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let d : Fin n → ℚ := fun i => (if i = i0 then 1 else 0) - (if i = i1 then 1 else 0)
  have hC : slCoroot n hn = Matrix.diagonal d := by
    ext i j
    simp only [slCoroot, Matrix.of_apply, Matrix.diagonal_apply, d]
    by_cases h : i = j
    · subst h; simp [i0, i1]
    · have a1 : ¬ (i = i0 ∧ j = i0) := fun ⟨p, q⟩ => h (p.trans q.symm)
      have a2 : ¬ (i = i1 ∧ j = i1) := fun ⟨p, q⟩ => h (p.trans q.symm)
      simp only [i0, i1] at a1 a2
      simp [h, a1, a2]
  have tC : (slCoroot n hn).trace = 0 := by
    rw [hC, Matrix.trace_diagonal]
    simp [d, Finset.sum_sub_distrib]
  have sq : (slCoroot n hn * slCoroot n hn).trace = 2 := by
    rw [hC, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have : ∀ i, d i * d i = (if i = i0 then 1 else 0) + (if i = i1 then 1 else 0) := by
      intro i
      simp only [d]
      by_cases a : i = i0
      · have : i ≠ i1 := by rw [a]; exact h01
        simp [a, this, h01]
      · by_cases b : i = i1 <;> simp [a, b, Ne.symm h01]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  refine ⟨tC, ?_, ?_⟩
  · unfold slTraceForm; rw [sq]; norm_num
  · rw [Matrix.fromBlocks_multiply]
    have sq' : ∑ i, (slCoroot n hn * slCoroot n hn) i i = 2 := sq
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sq']
    norm_num


theorem s1 : ∀ N : ℕ, (∑ j ∈ Finset.range N, (j : ℚ)) = N * (N - 1) / 2
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, s1 N]; push_cast; ring

theorem s2 : ∀ N : ℕ, (∑ j ∈ Finset.range N, (j : ℚ) ^ 2) = (N - 1) * N * (2 * N - 1) / 6
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, s2 N]; push_cast; ring

theorem c3 : ∀ m : ℕ, (((m + 2).choose 3 : ℕ) : ℚ) = (m + 2) * (m + 1) * m / 6
  | 0 => by simp
  | m + 1 => by
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.choose_succ_succ, Nat.cast_add, c3 m,
      Nat.cast_choose_two]
    push_cast; ring

theorem part1 : ∀ m : ℕ, (1 / 2 : ℚ) * sl2WeightSqSum m = (Nat.choose (m + 2) 3 : ℚ) := by
  intro m
  unfold sl2WeightSqSum
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m : ℚ) - 2 * (j : ℚ)) ^ 2) (m + 1)]
  have e : ∀ j : ℕ, ((m : ℚ) - 2 * (j : ℚ)) ^ 2 = (m : ℚ) ^ 2 - (4 * m) * j + 4 * (j : ℚ) ^ 2 := by
    intro j; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [s1, s2, c3]
  push_cast; ring

theorem part2 : ∀ (N : ℕ) (hN : 2 ≤ N) (c : Fin N → ℕ),
      sl2TraceFormVal c = 2 ↔
        c ⟨1, by omega⟩ = 2 ∧ ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
  intro N hN c
  let i1 : Fin N := ⟨1, by omega⟩
  let f : Fin N → ℕ := fun m => c m * (m.1 + 2).choose 3
  have hv : sl2TraceFormVal c = ((∑ m, f m : ℕ) : ℚ) := by
    unfold sl2TraceFormVal
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [f]; push_cast; rw [← part1 m.1]; ring
  have big : ∀ m : Fin N, 2 ≤ m.1 → 4 ≤ (m.1 + 2).choose 3 := by
    intro m hm
    have := Nat.choose_le_choose 3 (show 4 ≤ m.1 + 2 by omega)
    simpa using this
  have f1 : f i1 = c i1 := by simp [f, i1]
  have single : (∀ m : Fin N, 2 ≤ m.1 → c m = 0) → ∑ m, f m = c i1 := by
    intro h0
    rw [Finset.sum_eq_single i1, f1]
    · intro b _ hb
      simp only [f]
      by_cases h : 2 ≤ b.1
      · rw [h0 b h, zero_mul]
      · have : b.1 = 0 := by
          have : b.1 ≠ 1 := fun e => hb (Fin.ext e)
          omega
        rw [this]; simp
    · simp
  rw [hv]
  constructor
  · intro h
    have h' : ∑ m, f m = 2 := by exact_mod_cast h
    have h0 : ∀ m : Fin N, 2 ≤ m.1 → c m = 0 := by
      intro m hm
      have le := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      rw [h'] at le
      have := big m hm
      simp only [f] at le
      by_contra hc
      have : 4 ≤ c m * (m.1 + 2).choose 3 :=
        le_trans this (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc))
      omega
    refine ⟨?_, h0⟩
    rw [single h0] at h'
    exact h'
  · rintro ⟨h1, h0⟩
    rw [single h0]
    simp only [i1, h1]
    norm_num

end OMA.S_mo_406742

open OMA.S_mo_406742 in
theorem OMA.solution : type_of% @OMA.S_mo_406742.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩
