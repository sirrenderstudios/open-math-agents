-- Upstream: statements/mo-458327.lean (declaration OMA.S_mo_458327.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_458327
import Mathlib.Logic.Basic
import Mathlib

namespace OMA.S_mo_458327

theorem step (p : IntPoly) (N a : Nat) (ha : 1 ≤ a) (hN : 1 ≤ N) (hz : ∀ k, N < k → p k = 0) :
    (∀ k, N + a < k → polyMulOneMinus p a k = 0) ∧
    polyMulOneMinus p a (N + a) = -p N ∧
    polyMulOneMinus p a (N + a - 1) = (if a = 1 then p N else 0) - p (N - 1) := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · simp only [polyMulOneMinus]
    rw [if_neg (by omega), hz k (by omega), hz (k - a) (by omega), sub_zero]
  · simp only [polyMulOneMinus]
    rw [if_neg (by omega), hz (N + a) (by omega), show N + a - a = N by omega, zero_sub]
  · simp only [polyMulOneMinus]
    rw [if_neg (by omega), show N + a - 1 - a = N - 1 by omega]
    by_cases h1 : a = 1
    · subst h1
      simp
    · rw [if_neg h1, hz (N + a - 1) (by omega)]

theorem base (a : Nat) (ha : 1 ≤ a) :
    (∀ k, a < k → polyMulOneMinus polyOne a k = 0) ∧
    polyMulOneMinus polyOne a a = -1 ∧
    polyMulOneMinus polyOne a (a - 1) = (if a = 1 then 1 else 0) := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · simp only [polyMulOneMinus, polyOne]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · simp only [polyMulOneMinus, polyOne]
    rw [if_neg (by omega), if_neg (by omega), Nat.sub_self, if_pos rfl]
    norm_num
  · simp only [polyMulOneMinus, polyOne]
    rw [if_pos (by omega)]
    by_cases h1 : a = 1
    · subst h1; simp
    · rw [if_neg (by omega), if_neg h1]

theorem part3 : forall a : Fin 5 -> Nat, (forall i : Fin 5, a i >= 1) ->
      weightDenom a 0 = 1 /\
      (forall k : Nat, k >= weightSum a -> remainderNum a k = 0) /\
      remainderNum a 0 = 1 - (countWeightOne a : Int) := by
  intro a ha
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  have h4 := ha 4
  have zero_at : ∀ (p : IntPoly) (b : Nat), 1 ≤ b → polyMulOneMinus p b 0 = p 0 := by
    intro p b hb
    simp only [polyMulOneMinus]
    rw [if_pos (by omega)]
  have hD0 : weightDenom a 0 = 1 := by
    simp only [weightDenom]
    rw [zero_at _ _ h4, zero_at _ _ h3, zero_at _ _ h2, zero_at _ _ h1, zero_at _ _ h0]
    simp [polyOne]
  obtain ⟨z1, e1, f1⟩ := base (a 0) h0
  obtain ⟨z2, e2, f2⟩ := step _ (a 0) (a 1) h1 h0 z1
  obtain ⟨z3, e3, f3⟩ := step _ (a 0 + a 1) (a 2) h2 (by omega) z2
  obtain ⟨z4, e4, f4⟩ := step _ (a 0 + a 1 + a 2) (a 3) h3 (by omega) z3
  obtain ⟨z5, e5, f5⟩ := step _ (a 0 + a 1 + a 2 + a 3) (a 4) h4 (by omega) z4
  simp only [f4, f3, f2, f1, e4, e3, e2, e1] at e5 f5
  have hW : weightSum a = a 0 + a 1 + a 2 + a 3 + a 4 := rfl
  have hD : weightDenom a = polyMulOneMinus (polyMulOneMinus (polyMulOneMinus (polyMulOneMinus (polyMulOneMinus polyOne (a 0)) (a 1)) (a 2)) (a 3)) (a 4) := rfl
  have R : ∀ k, remainderNum a k = ((if k = 0 then 1 else 0) - (if k = weightSum a + 1 then 1 else 0)) -
      ((if k = 0 then 0 else weightDenom a (k - 1)) + (countWeightOne a : Int) * weightDenom a k) :=
    fun k => rfl
  refine ⟨hD0, fun k hk => ?_, ?_⟩
  · rw [R k, if_neg (show k ≠ 0 by rw [hW] at hk; omega), hD]
    rcases Nat.lt_trichotomy k (weightSum a + 1) with hlt | heq | hgt
    · have hkW : k = a 0 + a 1 + a 2 + a 3 + a 4 := by rw [hW] at hk hlt; omega
      rw [if_neg (by omega), hkW, e5, f5]
      simp only [countWeightOne]
      have q0 : ∀ i : Fin 5, (a i = 1 ∨ a i ≠ 1) := fun i => em _
      rcases q0 0 with g0 | g0 <;> rcases q0 1 with g1 | g1 <;> rcases q0 2 with g2 | g2 <;>
        rcases q0 3 with g3 | g3 <;> rcases q0 4 with g4 | g4 <;> simp [g0, g1, g2, g3, g4]
    · rw [if_pos heq, heq, hW, show a 0 + a 1 + a 2 + a 3 + a 4 + 1 - 1 = a 0 + a 1 + a 2 + a 3 + a 4 by omega,
        e5, z5 _ (by omega)]
      norm_num
    · rw [if_neg (by omega), z5 _ (by rw [hW] at hgt; omega), z5 _ (by rw [hW] at hgt; omega)]
      norm_num
  · rw [R 0, hD0]
    simp

theorem part1 : forall h01 h02 : Nat, h01 = 0 -> surfaceChi h01 h02 >= 1 /\ surfaceChi h01 h02 ≠ 0 := by
  intro h01 h02 h
  subst h
  simp only [surfaceChi]
  constructor <;> omega

theorem part2 : p4HypersurfaceChi 5 = 0 /\ forall d : Nat, d >= 6 -> p4HypersurfaceChi d <= -4 := by
  refine ⟨by decide, fun d hd => ?_⟩
  simp only [p4HypersurfaceChi, choose4]
  have hm : (5 : Int) ≤ ((d - 1 : Nat) : Int) := by omega
  set m : Int := ((d - 1 : Nat) : Int)
  have hP : (120 : Int) ≤ m * (m - 1) * (m - 2) * (m - 3) := by
    have a1 : (0 : Int) ≤ m - 5 := by linarith
    have b1 : (20 : Int) ≤ m * (m - 1) := by nlinarith
    have b2 : (6 : Int) ≤ (m - 2) * (m - 3) := by nlinarith
    nlinarith
  have : (5 : Int) ≤ m * (m - 1) * (m - 2) * (m - 3) / 24 := by
    rw [Int.le_ediv_iff_mul_le (by norm_num)]
    linarith
  linarith

theorem part4 : (IsWellFormedWeights fletcherWeights /\
     fletcherDeg = weightSum fletcherWeights + 1 /\
     (forall i : Fin 5, fletcherDeg % fletcherWeights i = 0) /\
     (forall x : Fin 5 -> Int,
       (12 * (x 0) ^ 11 = 0 /\ 6 * (x 1) ^ 5 = 0 /\ 6 * (x 2) ^ 5 = 0 /\
        4 * (x 3) ^ 3 = 0 /\ 4 * (x 4) ^ 3 = 0) -> forall i : Fin 5, x i = 0) /\
     IsTerminalCyclicQuotient 2 1 1 1 /\
     IsTerminalCyclicQuotient 3 1 2 2 /\
     countWeightOne fletcherWeights = 1 /\
     remainderNum fletcherWeights 0 = 0) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [IsWellFormedWeights, fletcherWeights]
    norm_num
  · intro i
    fin_cases i <;> rfl
  · rintro x ⟨h0, h1, h2, h3, h4⟩ i
    have k0 : x 0 = 0 := pow_eq_zero_iff (n := 11) (by norm_num) |>.mp (by linarith)
    have k1 : x 1 = 0 := pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (by linarith)
    have k2 : x 2 = 0 := pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (by linarith)
    have k3 : x 3 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith)
    have k4 : x 4 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linarith)
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4
  · refine ⟨le_refl _, fun k hk1 hk2 => ?_⟩
    interval_cases k
    norm_num
  · refine ⟨by norm_num, fun k hk1 hk2 => ?_⟩
    interval_cases k <;> norm_num
  · have h := (part3 fletcherWeights (by intro i; fin_cases i <;> decide)).2.2
    rw [h]
    rfl

end OMA.S_mo_458327

open OMA.S_mo_458327 in
theorem OMA.solution : type_of% @OMA.S_mo_458327.main := ⟨part1, part2, part3, part4⟩
