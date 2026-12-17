-- Upstream: statements/mo-311820.lean (declaration OMA.S_mo_311820.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_311820
import Mathlib

open OMA.S_mo_311820

namespace OMA.S_mo_311820.Aux

variable {K : Type}

theorem add_zero' (F : FieldData K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem self_add (F : FieldData K) (x : K) (h : F.add x x = x) : x = F.zero := by
  have : F.add (F.add x x) (F.neg x) = F.add x (F.neg x) := by rw [h]
  rw [F.add_assoc, F.add_neg, add_zero'] at this
  rw [this]

theorem mul_zero' (F : FieldData K) (a : K) : F.mul a F.zero = F.zero := by
  apply self_add
  rw [← F.left_distrib, F.zero_add]

def toCommRing (F : FieldData K) : CommRing K :=
  letI : Zero K := ⟨F.zero⟩
  letI : Add K := ⟨F.add⟩
  letI : Neg K := ⟨F.neg⟩
  letI : One K := ⟨F.one⟩
  { add := F.add
    zero := F.zero
    neg := F.neg
    mul := F.mul
    one := F.one
    add_assoc := F.add_assoc
    zero_add := F.zero_add
    add_zero := add_zero' F
    add_comm := F.add_comm
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fun a => by
      show F.mul a F.one = a
      rw [F.mul_comm, F.one_mul]
    left_distrib := F.left_distrib
    right_distrib := fun a b c => by
      show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
      rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
    zero_mul := fun a => by
      show F.mul F.zero a = F.zero
      rw [F.mul_comm, mul_zero']
    mul_zero := mul_zero' F
    neg_add_cancel := fun a => by
      show F.add (F.neg a) a = F.zero
      rw [F.add_comm, F.add_neg]
    mul_comm := F.mul_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem eq_zero_of_mul (F : FieldData K) (a b : K) (ha : a ≠ F.zero) (h : F.mul a b = F.zero) :
    b = F.zero := by
  have e : b = F.mul (F.inv a) (F.mul a b) := by
    rw [← F.mul_assoc, F.mul_comm (F.inv a), F.mul_inv_cancel a ha, F.one_mul]
  rw [e, h, mul_zero']

theorem mul_ne_zero' (F : FieldData K) (a b : K) (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := fun h => hb (eq_zero_of_mul F a b ha h)

theorem fPow_ne (F : FieldData K) (q : K) (hq : q ≠ F.zero) (n : ℕ) : fPow F q n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ n ih => exact mul_ne_zero' F _ _ ih hq

theorem fPow_eq (F : FieldData K) (q : K) (n : ℕ) :
    letI := toCommRing F
    fPow F q n = q ^ n := by
  letI := toCommRing F
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    rfl

theorem tele (F : FieldData K) (q : K) (n : ℕ) :
    letI := toCommRing F
    (q ^ 2 - 1) * qIntScaled F q n = q ^ (2 * n) - 1 := by
  letI := toCommRing F
  induction n with
  | zero =>
    show (q ^ 2 - 1) * 0 = q ^ 0 - 1
    ring
  | succ n ih =>
    have e : qIntScaled F q (n + 1) = qIntScaled F q n + q ^ (2 * n) := by
      rw [← fPow_eq]; rfl
    rw [e, mul_add, ih]
    ring

end OMA.S_mo_311820.Aux

open OMA.S_mo_311820.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_311820.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K F q n
    letI := toCommRing F
    have := tele F q n
    rw [← fPow_eq, ← fPow_eq] at this
    exact this
  · intro K F q ⟨hq0, hq⟩
    letI := toCommRing F
    have hinv : F.inv q ≠ F.zero := by
      intro h
      have := F.mul_inv_cancel q hq0
      rw [h, mul_zero'] at this
      exact F.one_ne_zero this.symm
    have hS : ∀ n, qIntScaled F q (n + 1) ≠ F.zero := by
      intro n h
      have := tele F q (n + 1)
      rw [h] at this
      have h1 : q ^ (2 * (n + 1)) = 1 := by
        have h2 : (q ^ 2 - 1) * (0 : K) = 0 := mul_zero _
        exact (sub_eq_zero.mp (this.symm.trans h2))
      apply hq (2 * (n + 1)) (by omega)
      rw [fPow_eq]
      exact h1
    have hI : ∀ n, 1 ≤ n → qInt F q n ≠ F.zero := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact mul_ne_zero' F _ _ (fPow_ne F _ hinv m) (hS m)
    refine ⟨hI, fun n => ?_⟩
    induction n with
    | zero => exact F.one_ne_zero
    | succ n ih => exact mul_ne_zero' F _ _ ih (hI (n + 1) (by omega))
  · intro K F q m hm hq0 hqm hq2
    letI := toCommRing F
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := tele F q (m + 1)
    rw [fPow_eq] at hqm hq2
    have hqm' : q ^ (m + 1) = (1 : K) := hqm
    have h0 : q ^ (2 * (m + 1)) - 1 = 0 := by
      rw [mul_comm, pow_mul, hqm', one_pow, sub_self]
    rw [h0] at this
    have hne : q ^ 2 - 1 ≠ F.zero := fun h => hq2 (sub_eq_zero.mp h)
    have hz := eq_zero_of_mul F _ _ hne this
    show F.mul _ (qIntScaled F q (m + 1)) = F.zero
    rw [hz, mul_zero']
  · intro K F d c
    letI := toCommRing F
    have hsum : ∀ (d : ℕ) (g : Fin d → K), fSumFin F g = ∑ j, g j := by
      intro d
      induction d with
      | zero => intro g; rfl
      | succ d ih =>
        intro g
        rw [Fin.sum_univ_castSucc, ← ih]
        rfl
    have hb : basisLinComb F c = c := by
      funext i
      unfold basisLinComb
      rw [hsum]
      rw [Finset.sum_eq_single i]
      · show c i * (if i.val = i.val then (1 : K) else 0) = c i
        simp
      · intro j _ hj
        show c j * (if i.val = j.val then (1 : K) else 0) = 0
        rw [if_neg (fun h => hj (Fin.ext h).symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨hb, fun h j => ?_⟩
    rw [hb] at h
    exact congrFun h j
  · intro K F two h2 h22 σ hσ
    have e : σ.fn two = two := by
      show σ.fn (F.add F.one F.one) = F.add F.one F.one
      rw [σ.map_add, σ.map_one]
    rw [e] at hσ
    apply h22
    conv_lhs => rhs; rw [hσ]
    exact F.mul_inv_cancel _ h2
  · intro m hm
    have e : ∀ m, twoIntPow m = 2 ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [twoIntPow, ih, pow_succ, mul_comm]
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    omega
