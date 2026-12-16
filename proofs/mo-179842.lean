-- Upstream: statements/mo-179842.lean (declaration OMA.S_mo_179842.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_179842
import Mathlib

open OMA.S_mo_179842

namespace OMA.Aux179842

lemma ext2 {K : Type*} [Field K] (A B : Fin 2 → Fin 2 → K) (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma massoc {K : Type*} [Field K] (A B C : Fin 2 → Fin 2 → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply ext2 <;> simp only [matMul] <;> ring

lemma idmul {K : Type*} [Field K] (A : Fin 2 → Fin 2 → K) : matMul matId A = A := by
  apply ext2 <;> simp [matMul, matId]

lemma mulid {K : Type*} [Field K] (A : Fin 2 → Fin 2 → K) : matMul A matId = A := by
  apply ext2 <;> simp [matMul, matId]

lemma nondiag {K : Type*} [Field K] (α : K) : ¬ IsDiagOver (upMatrix (α + α) (α * α)) := by
  rintro ⟨P, Q, d₁, d₂, hPQ, hQP, hD⟩
  set N : Fin 2 → Fin 2 → K := fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j
    with hN
  have hN00 : N 0 0 = α := by simp [hN, upMatrix, matDiag] <;> ring
  have hN01 : N 0 1 = 1 := by simp [hN, upMatrix, matDiag]
  have hN10 : N 1 0 = -(α * α) := by simp [hN, upMatrix, matDiag]
  have hN11 : N 1 1 = -α := by simp [hN, upMatrix, matDiag]
  have hNN : matMul N N = matDiag 0 0 := by
    apply ext2 <;> simp only [matMul, hN00, hN01, hN10, hN11] <;> simp [matDiag] <;> ring
  have hD' : matMul Q (matMul N P) = matDiag (d₁ - α) (d₂ - α) := by
    have e1 := congrFun (congrFun hD 0) 0
    have e2 := congrFun (congrFun hD 0) 1
    have e3 := congrFun (congrFun hD 1) 0
    have e4 := congrFun (congrFun hD 1) 1
    have f1 := congrFun (congrFun hQP 0) 0
    have f2 := congrFun (congrFun hQP 0) 1
    have f3 := congrFun (congrFun hQP 1) 0
    have f4 := congrFun (congrFun hQP 1) 1
    simp only [matMul, matDiag, matId, upMatrix] at e1 e2 e3 e4 f1 f2 f3 f4
    simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      zero_ne_one] at e1 e2 e3 e4 f1 f2 f3 f4
    apply ext2 <;> simp only [matMul, hN00, hN01, hN10, hN11] <;> simp [matDiag]
    · linear_combination e1 - α * f1
    · linear_combination e2 - α * f2
    · linear_combination e3 - α * f3
    · linear_combination e4 - α * f4
  have hsq : matMul (matDiag (d₁ - α) (d₂ - α)) (matDiag (d₁ - α) (d₂ - α)) = matDiag 0 0 := by
    rw [← hD', massoc, massoc, ← massoc P Q, hPQ, idmul, ← massoc N N, hNN]
    apply ext2 <;> simp [matMul, matDiag]
  have z1 := congrFun (congrFun hsq 0) 0
  have z2 := congrFun (congrFun hsq 1) 1
  simp [matMul, matDiag] at z1 z2
  have hrec : N = matMul P (matMul (matMul Q (matMul N P)) Q) := by
    rw [massoc, massoc, hPQ, mulid, ← massoc, hPQ, idmul]
  rw [hD'] at hrec
  have := congrFun (congrFun hrec 0) 1
  rw [hN01] at this
  simp [matMul, matDiag, z1, z2] at this

end OMA.Aux179842

open OMA.Aux179842 in
theorem OMA.solution : type_of% @OMA.S_mo_179842.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ a c α β hs hp
    subst hs hp
    constructor
    · intro hd heq
      subst heq
      exact nondiag α hd
    · intro hne
      have hd : β - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      refine ⟨fun i j => ![![1, 1], ![-β, -α]] i j,
        fun i j => ![![-α / (β - α), -1 / (β - α)], ![β / (β - α), 1 / (β - α)]] i j,
        α, β, ?_, ?_, ?_⟩ <;> apply ext2 <;> simp [matMul, matId, matDiag, upMatrix] <;>
        field_simp <;> ring
  · intro K _ α
    refine ⟨?_, ?_⟩
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [upMatrix, matDiag] at this
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matMul, upMatrix, matDiag] <;> ring
  · intro p m a hp hm h
    have hpp : p.Prime := Nat.prime_def.mpr hp
    have hfact : Fact p.Prime := ⟨hpp⟩
    have hn : a.natAbs * a.natAbs = 4 * p ^ (2 * m - 1) := by
      have := congrArg Int.natAbs h
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have ha0 : a.natAbs ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn; exact hpp.ne_zero hn.1
    have v := congrArg (padicValNat p) hn
    rw [padicValNat.mul ha0 ha0, padicValNat.mul (by norm_num) (pow_ne_zero _ hpp.ne_zero),
      padicValNat.prime_pow] at v
    by_cases h2 : p = 2
    · subst h2
      have : padicValNat 2 4 = 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
      omega
    · have : padicValNat p 4 = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hd
        have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd)
        exact h2 this
      omega
  · intro K _ p m
    have : (p ^ m + p ^ m) = p ^ m + p ^ m ∧ p ^ (2 * m) = p ^ m * p ^ m := ⟨rfl, by ring⟩
    rw [this.2]
    exact nondiag (p ^ m)
