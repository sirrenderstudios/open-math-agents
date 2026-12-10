-- Upstream: statements/mo-337751.lean (declaration OMA.S_mo_337751.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_337751
import Mathlib

namespace OMA.S_mo_337751

open Matrix

def fZ (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
def fN (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

theorem coe_elemSL {n : ℕ} (p q : Fin n) (h : p ≠ q) (m : ℤ) :
    ((elemSL p q h m : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      1 + Matrix.single p q m := rfl

theorem corner_coe {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    ((cornerSL hn m : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      1 + Matrix.single (fZ n hn) (fN n hn) m := rfl

theorem opp_coe {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    ((oppCornerSL hn m : SpecialLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      1 + Matrix.single (fN n hn) (fZ n hn) m := rfl

theorem fZ_ne_fN {n : ℕ} (hn : 2 ≤ n) : fZ n hn ≠ fN n hn := by
  intro h
  have := congrArg Fin.val h
  simp [fZ, fN] at this
  omega

theorem elemSL_zero {n : ℕ} (p q : Fin n) (h : p ≠ q) : elemSL p q h 0 = 1 := by
  apply Subtype.ext
  show 1 + Matrix.single p q (0 : ℤ) = 1
  rw [Matrix.single_zero, add_zero]

theorem elemSL_mul {n : ℕ} (p q : Fin n) (h : p ≠ q) (a b : ℤ) :
    elemSL p q h a * elemSL p q h b = elemSL p q h (a + b) := by
  apply Subtype.ext
  show (1 + Matrix.single p q a) * (1 + Matrix.single p q b) = 1 + Matrix.single p q (a + b)
  have h0 : Matrix.single p q a * Matrix.single p q b = 0 := by simp [Ne.symm h]
  rw [mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, h0, add_zero, Matrix.single_add]
  abel

theorem elemSL_inv {n : ℕ} (p q : Fin n) (h : p ≠ q) (a : ℤ) :
    (elemSL p q h a)⁻¹ = elemSL p q h (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [elemSL_mul, add_neg_cancel, elemSL_zero])

theorem elemSL_zpow {n : ℕ} (p q : Fin n) (h : p ≠ q) (a : ℤ) (k : ℤ) :
    (elemSL p q h a) ^ k = elemSL p q h (k * a) := by
  induction k using Int.induction_on with
  | zero => rw [_root_.zpow_zero, zero_mul, elemSL_zero]
  | succ k ih =>
    rw [_root_.zpow_add_one, ih, elemSL_mul]
    congr 1
    ring
  | pred k ih =>
    rw [_root_.zpow_sub_one, ih, elemSL_inv, elemSL_mul]
    congr 1
    ring

theorem mul_elem_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (c : ℤ) (i j : Fin n) :
    (A * (1 + Matrix.single p q c)) i j = A i j + (if q = j then A i p * c else 0) := by
  rw [mul_add, mul_one, Matrix.add_apply]
  congr 1
  by_cases hq : q = j
  · subst hq
    simp
  · rw [if_neg hq]
    exact Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hq) _

theorem elem_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (c : ℤ) (i j : Fin n) :
    ((1 + Matrix.single p q c) * A) i j = A i j + (if p = i then c * A q j else 0) := by
  rw [add_mul, one_mul, Matrix.add_apply]
  congr 1
  by_cases hp : p = i
  · subst hp
    simp
  · rw [if_neg hp]
    exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hp) _

theorem elem_upper {n : ℕ} (p q : Fin n) (h : p ≠ q) (hlt : p < q) (m : ℤ) :
    IsUpperUni (elemSL p q h m) := by
  constructor
  · intro i
    show (1 + Matrix.single p q m) i i = 1
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    rw [if_neg]
    · simp
    · rintro ⟨rfl, rfl⟩
      exact h rfl
  · intro i j hji
    show (1 + Matrix.single p q m) i j = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.ne_of_gt hji), Matrix.single_apply]
    rw [if_neg]
    · simp
    · rintro ⟨rfl, rfl⟩
      exact absurd (lt_trans hji hlt) (lt_irrefl _)

theorem fZ_lt_fN {n : ℕ} (hn : 2 ≤ n) : fZ n hn < fN n hn := by
  rw [Fin.lt_def]
  simp [fZ, fN]
  omega

theorem corner_upper {n : ℕ} (hn : 2 ≤ n) (m : ℤ) : IsUpperUni (cornerSL hn m) :=
  elem_upper _ _ _ (fZ_lt_fN hn) m

theorem commute_apply {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) (p q : Fin n) (h : p ≠ q)
    (hc : A * elemSL p q h 1 = elemSL p q h 1 * A) (i j : Fin n) :
    (if q = j then A.1 i p else 0) = (if p = i then A.1 q j else 0) := by
  have := congrArg (fun X : SpecialLinearGroup (Fin n) ℤ => X.1 i j) hc
  change ((A.1 * (1 + Matrix.single p q 1) : Matrix (Fin n) (Fin n) ℤ)) i j =
    (((1 + Matrix.single p q 1) * A.1 : Matrix (Fin n) (Fin n) ℤ)) i j at this
  rw [mul_elem_apply, elem_mul_apply] at this
  simpa using this

theorem part1 {n : ℕ} (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ) :
    InCenterU A ↔ ∃ m : ℤ, A = cornerSL hn m := by
  constructor
  · rintro ⟨hU, hc⟩
    refine ⟨A.1 (fZ n hn) (fN n hn), ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    show A.1 i j = (1 + Matrix.single (fZ n hn) (fN n hn) (A.1 (fZ n hn) (fN n hn))) i j
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [if_neg (ne_of_lt hij), zero_add]
      by_cases hZN : fZ n hn = i ∧ fN n hn = j
      · rw [if_pos hZN, ← hZN.1, ← hZN.2]
      · rw [if_neg hZN]
        by_cases hjN : j = fN n hn
        · have hZi : fZ n hn ≠ i := fun e => hZN ⟨e, hjN.symm⟩
          have hZlt : fZ n hn < i := by
            rw [Fin.lt_def]
            have : (fZ n hn).val ≠ i.val := fun e => hZi (Fin.ext e)
            simp [fZ] at this ⊢
            omega
          have := commute_apply A (fZ n hn) i (ne_of_lt hZlt)
            (hc _ (elem_upper _ _ _ hZlt 1)) (fZ n hn) j
          rw [if_neg (ne_of_lt hij), if_pos rfl] at this
          exact this.symm
        · have hjlt : j < fN n hn := by
            rw [Fin.lt_def]
            have : j.val ≠ (fN n hn).val := fun e => hjN (Fin.ext e)
            have := j.isLt
            simp [fN] at *
            omega
          have := commute_apply A j (fN n hn) (ne_of_lt hjlt)
            (hc _ (elem_upper _ _ _ hjlt 1)) i (fN n hn)
          rw [if_pos rfl, if_neg (Ne.symm (ne_of_lt hij))] at this
          exact this
    · rw [if_pos rfl, hU.1 i, if_neg]
      · simp
      · rintro ⟨h1, h2⟩
        exact fZ_ne_fN hn (h1.trans h2.symm)
    · rw [if_neg (Ne.symm (ne_of_lt hji)), hU.2 i j hji, if_neg]
      · simp
      · rintro ⟨h1, h2⟩
        have h3 := fZ_lt_fN hn
        rw [h1, h2] at h3
        exact absurd (lt_trans hji h3) (lt_irrefl _)
  · rintro ⟨m, rfl⟩
    refine ⟨corner_upper hn m, fun B hB => ?_⟩
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    show ((1 + Matrix.single (fZ n hn) (fN n hn) m) * B.1) i j =
      (B.1 * (1 + Matrix.single (fZ n hn) (fN n hn) m)) i j
    rw [mul_elem_apply, elem_mul_apply]
    congr 1
    have hBN : B.1 (fN n hn) j = if fN n hn = j then 1 else 0 := by
      split_ifs with h
      · rw [← h]; exact hB.1 _
      · apply hB.2
        rw [Fin.lt_def]
        have : (fN n hn).val ≠ j.val := fun e => h (Fin.ext e)
        have := j.isLt
        simp [fN] at *
        omega
    have hBZ : B.1 i (fZ n hn) = if fZ n hn = i then 1 else 0 := by
      split_ifs with h
      · rw [← h]; exact hB.1 _
      · apply hB.2
        rw [Fin.lt_def]
        have : (fZ n hn).val ≠ i.val := fun e => h (Fin.ext e)
        simp [fZ] at *
        omega
    rw [hBN, hBZ]
    split_ifs <;> simp

theorem corner_inj {n : ℕ} (hn : 2 ≤ n) : Function.Injective (cornerSL hn) := by
  intro a b h
  have := congrArg (fun X : SpecialLinearGroup (Fin n) ℤ => X.1 (fZ n hn) (fN n hn)) h
  change (1 + Matrix.single (fZ n hn) (fN n hn) a) (fZ n hn) (fN n hn) =
    (1 + Matrix.single (fZ n hn) (fN n hn) b) (fZ n hn) (fN n hn) at this
  simp only [Matrix.add_apply, Matrix.single_apply_same,
    Matrix.one_apply_ne (fZ_ne_fN hn)] at this
  simpa using this

theorem corner_zpow {n : ℕ} (hn : 2 ≤ n) (a k : ℤ) : cornerSL hn a ^ k = cornerSL hn (k * a) :=
  elemSL_zpow _ _ _ a k

theorem part2 {n : ℕ} (hn : 2 ≤ n) :
    cornerSL hn 0 = 1 ∧
      (∀ m k : ℤ, cornerSL hn m * cornerSL hn k = cornerSL hn (m + k)) ∧
      Function.Injective (cornerSL hn) ∧
      (∀ A : SpecialLinearGroup (Fin n) ℤ,
        (InCenterU A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
          (A = cornerSL hn 1 ∨ A = cornerSL hn (-1))) := by
  refine ⟨elemSL_zero _ _ _, fun m k => elemSL_mul _ _ _ m k, corner_inj hn, fun A => ?_⟩
  constructor
  · rintro ⟨hA, hgen⟩
    obtain ⟨a, rfl⟩ := (part1 hn A).1 hA
    obtain ⟨k, hk⟩ := hgen (cornerSL hn 1) ((part1 hn _).2 ⟨1, rfl⟩)
    rw [corner_zpow] at hk
    have h1 := corner_inj hn hk
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1.symm with ⟨_, h⟩ | ⟨_, h⟩
    · left; rw [h]
    · right; rw [h]
  · intro hA
    refine ⟨(part1 hn A).2 (by rcases hA with h | h <;> exact ⟨_, h⟩), fun B hB => ?_⟩
    obtain ⟨m, rfl⟩ := (part1 hn B).1 hB
    rcases hA with rfl | rfl
    · exact ⟨m, by rw [corner_zpow, mul_one]⟩
    · exact ⟨-m, by rw [corner_zpow]; congr 1; ring⟩

theorem comm_elem {n : ℕ} (p r q : Fin n) (hpr : p ≠ r) (hrq : r ≠ q) (hpq : p ≠ q) (m : ℤ) :
    elemSL p r hpr 1 * elemSL r q hrq m * (elemSL p r hpr 1)⁻¹ * (elemSL r q hrq m)⁻¹ =
      elemSL p q hpq m := by
  rw [elemSL_inv, elemSL_inv]
  apply Subtype.ext
  show (1 + Matrix.single p r 1) * (1 + Matrix.single r q m) * (1 + Matrix.single p r (-1)) *
    (1 + Matrix.single r q (-m)) = 1 + Matrix.single p q m
  simp [mul_add, add_mul, Ne.symm hpr, Ne.symm hrq, Ne.symm hpq]
  ext i j
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Fin.ext_iff] at *
  split_ifs <;> first | ring | omega

theorem part4 {n : ℕ} (hn : 2 ≤ n) :
    (∀ m : ℤ, weylTheta hn * cornerSL hn m * (weylTheta hn)⁻¹ = oppCornerSL hn (-m)) ∧
      (weylTheta hn) ^ (4 : ℕ) = 1 := by
  have hZN := fZ_ne_fN hn
  have hW : (weylTheta hn).1 =
      1 + Matrix.single (fZ n hn) (fZ n hn) (-1) + Matrix.single (fN n hn) (fN n hn) (-1) +
        Matrix.single (fZ n hn) (fN n hn) 1 + Matrix.single (fN n hn) (fZ n hn) (-1) := by
    show (1 + Matrix.single (fZ n hn) (fN n hn) 1) * (1 + Matrix.single (fN n hn) (fZ n hn) (-1)) *
      (1 + Matrix.single (fZ n hn) (fN n hn) 1) = _
    simp [mul_add, add_mul, hZN, Ne.symm hZN]
    ext i j
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.ext_iff] at *
    split_ifs <;> first | ring | omega
  refine ⟨fun m => ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    show (weylTheta hn).1 * (1 + Matrix.single (fZ n hn) (fN n hn) m) =
      (1 + Matrix.single (fN n hn) (fZ n hn) (-m)) * (weylTheta hn).1
    rw [hW]
    simp [mul_add, add_mul, hZN, Ne.symm hZN]
    ext i j
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.ext_iff] at *
    split_ifs <;> first | ring | omega
  · have h2 : (weylTheta hn).1 * (weylTheta hn).1 =
        1 + Matrix.single (fZ n hn) (fZ n hn) (-2) + Matrix.single (fN n hn) (fN n hn) (-2) := by
      rw [hW]
      simp [mul_add, add_mul, hZN, Ne.symm hZN]
      ext i j
      simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
        Fin.ext_iff] at *
      split_ifs <;> first | ring | omega
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
    apply Subtype.ext
    show (weylTheta hn).1 * (weylTheta hn).1 * ((weylTheta hn).1 * (weylTheta hn).1) = 1
    rw [h2]
    simp [mul_add, add_mul, hZN, Ne.symm hZN]
    ext i j
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
      Fin.ext_iff] at *
    split_ifs <;> first | ring | omega

theorem upper_mul_corner {n : ℕ} (hn : 2 ≤ n) (U : SpecialLinearGroup (Fin n) ℤ)
    (hU : IsUpperUni U) (m : ℤ) : IsUpperUni (U * cornerSL hn m) := by
  constructor
  · intro i
    show (U.1 * (1 + Matrix.single (fZ n hn) (fN n hn) m)) i i = 1
    rw [mul_elem_apply, hU.1 i]
    split_ifs with h
    · rw [hU.2 i (fZ n hn) (by rw [← h]; exact fZ_lt_fN hn)]
      simp
    · simp
  · intro i j hji
    show (U.1 * (1 + Matrix.single (fZ n hn) (fN n hn) m)) i j = 0
    rw [mul_elem_apply, hU.2 i j hji]
    rw [if_neg]
    · simp
    · intro h
      rw [← h, Fin.lt_def] at hji
      have := i.isLt
      simp [fN] at hji
      omega

theorem part5 {n : ℕ} (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin n) ℤ) (m : ℤ) :
    InBruhatBigCell g → InBruhatBigCell (g * cornerSL hn m) := by
  rintro ⟨L, D, U, hL, hD, hU, rfl⟩
  exact ⟨L, D, U * cornerSL hn m, hL, hD, upper_mul_corner hn U hU m, by rw [mul_assoc (L * D)]⟩

theorem part6 {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    IsHighestPosRoot i j ↔ i = ⟨0, by omega⟩ ∧ j = ⟨n - 1, by omega⟩ := by
  constructor
  · rintro ⟨_, h2, h3⟩
    constructor
    · apply Fin.ext
      by_contra hne
      exact h3 ⟨0, by omega⟩ (Fin.lt_def.mpr (by simp only at hne ⊢; omega))
    · apply Fin.ext
      by_contra hne
      have := j.isLt
      exact h2 ⟨n - 1, by omega⟩ (Fin.lt_def.mpr (by simp only at hne ⊢; omega))
  · rintro ⟨rfl, rfl⟩
    refine ⟨by rw [Fin.lt_def]; simp; omega, fun k hk => ?_, fun k hk => ?_⟩
    · rw [Fin.lt_def] at hk
      have := k.isLt
      simp at hk
      omega
    · rw [Fin.lt_def] at hk
      simp at hk

end OMA.S_mo_337751

open OMA.S_mo_337751 in
theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨fun n hn A => part1 hn A, fun n hn => part2 hn, ?_, fun n hn => part4 hn,
    fun n hn g m => part5 hn g m, fun n hn i j => part6 hn i j⟩
  intro n hn k hk0 hkn m
  exact comm_elem _ _ _ _ _ _ m
