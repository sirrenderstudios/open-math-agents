-- Upstream: statements/mo-328436.lean (declaration OMA.S_mo_328436.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_328436
import Mathlib

open OMA.S_mo_328436

namespace SB328436

variable {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)

lemma tw_sub (K B D : M) :
    twoPaMinusTwo I K (B + D) - twoPaMinusTwo I K B = twoPaMinusTwo I K D + 2 * I.dot B D := by
  simp only [twoPaMinusTwo, map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination I.symm D B

lemma four (K L H A B : M) (hL : L = (2 : ℤ) • H) (h2 : L = A + (2 : ℤ) • B) :
    4 * (twoPaMinusTwo I K H - twoPaMinusTwo I K B) =
      I.dot A (L + (2 : ℤ) • B + (2 : ℤ) • K) := by
  subst hL
  have e1 := congrArg (fun x => I.dot x x) h2
  have e2 := congrArg (fun x => I.dot x K) h2
  have e3 := congrArg (fun x => I.dot A x) h2
  simp only [twoPaMinusTwo, map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
  linear_combination e1 + 2 * e2 - e3 + 2 * I.symm B A

end SB328436

theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro M _ I K_X L_S H A B D K_S
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [K_S, twoPaMinusTwo, map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    · intro hL; subst hL; simp only [K_S, twoPaMinusTwo, map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    · intro hL hL2
      exact SB328436.four I (K_X + L_S) L_S H A B hL hL2
    · intro hH; subst hH; exact SB328436.tw_sub I _ B D
  · intro M _ I K_S H B D hH hHD hB hD hBD
    have key : 1 ≤ I.dot B D := by
      by_contra hlt
      have h0 : I.dot B D = 0 := by omega
      have ha : I.dot H D = I.dot D D := by
        rw [hHD]; simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; rw [h0]; ring
      have hb : I.dot H B = I.dot B B := by
        rw [hHD]; simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; rw [I.symm D B, h0]; ring
      have hx := hH.2 (I.dot H D • B - I.dot H B • D) (by simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
      simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at hx
      rw [I.symm D B, h0, ha, hb] at hx
      rw [ha] at hD
      rw [hb] at hB
      nlinarith [mul_pos (mul_pos hD hB) (add_pos hD hB)]
    have e := SB328436.tw_sub I K_S B D
    rw [← hHD] at e
    refine ⟨key, fun h2 => ?_, fun hor h2 => ?_⟩
    · linarith
    · rcases hor with h | h <;> linarith
  · intro M _ I K_S L_S H A B hL hL2 hAL hAB hAK
    have e := SB328436.four I K_S L_S H A B hL hL2
    simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at e
    linarith
  · refine ⟨⟨?_, fun x hx => ?_⟩, rfl, ?_, ?_, ?_⟩
    · show (0 : ℤ) < 2 * 2; norm_num
    · change (2 : ℤ) * x = 0 at hx
      show x * x ≤ 0
      have : x = 0 := by omega
      subst this; norm_num
    · show (0 : ℤ) < 2 * 1; norm_num
    · show (1 : ℤ) * (1 + -3) = 2 * (2 + -3); norm_num
    · show (1 : ℤ) * (1 + -3) = -2; norm_num
  · intro M _ I H_S C C' d e hd hCC K_S n n'
    have e1 := congrArg (fun x => I.dot x H_S) hCC
    have e2 := congrArg (fun x => I.dot C x) hCC
    have e3 := congrArg (fun x => I.dot C' x) hCC
    simp only [map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3
    simp only [K_S, n, n', twoPaMinusTwo, map_add, map_sub, map_neg, map_smul, map_zsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · linear_combination e1 + e * hd
    · linear_combination e2 - e3 + I.symm C' C
  · refine ⟨![3, 1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, 0, 0, 0], ![5, 1, 1, 3, 2, 2, 2],
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | rfl
      | decide
      | (funext i; fin_cases i <;> rfl)
      | (simp [cubicSurfaceLattice, twoPaMinusTwo]; done)
      | norm_num [cubicSurfaceLattice, twoPaMinusTwo]
