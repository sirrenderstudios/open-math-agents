-- Upstream: statements/mo-384007.lean (declaration OMA.S_mo_384007.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_384007
import Mathlib

open OMA.S_mo_384007

namespace SB384007

lemma pb_add (a b : ℕ) : pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
  simp only [pluckerBound]
  have h1 : a * (a - 1) ≤ a * (a + b - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : b * (b - 1) ≤ b * (a + b - 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul]; omega

lemma pb_sum : ∀ ds : List ℕ, (ds.map pluckerBound).sum ≤ pluckerBound ds.sum
  | [] => by simp [pluckerBound]
  | x :: xs => by
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact le_trans (Nat.add_le_add_left (pb_sum xs) _) (pb_add _ _)

lemma pb_mono {a b : ℕ} (h : a ≤ b) : pluckerBound a ≤ pluckerBound b :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

end SB384007

open SB384007 in
theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun ds => pb_sum ds, fun r d δ h => ⟨pb_mono h, ?_⟩⟩, ?_⟩
  · intro R _ α β γ δ b00 b01 b11
    simp only [quadricHurwitz, binQuadDisc, quadricRestrict, gl2ActSym2]
    ring
  · intro K _ h2 b00 b01 b11
    simp only [quadricHurwitz, binQuadDisc, quadricRestrict]
    constructor
    · intro hd
      have h4 : (4 : K) ≠ 0 := by
        have e : (4 : K) = 2 * 2 := by norm_num
        rw [e]; exact mul_ne_zero h2 h2
      have h0 : (4 : K) * (b01 * b01 - b00 * b11) = 0 := by linear_combination hd
      have hdet : b01 * b01 - b00 * b11 = 0 := (mul_eq_zero.mp h0).resolve_left h4
      by_cases h : b00 = 0 ∧ b01 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.1, h.2], by simp [h.2]⟩
      · refine ⟨b01, -b00, ?_, by ring, by linear_combination 2 * hdet⟩
        by_contra hc
        push_neg at hc
        exact h ⟨neg_eq_zero.mp hc.2, hc.1⟩
    · rintro ⟨u, v, huv, e1, e2⟩
      have f1 : b00 * u + b01 * v = 0 := (mul_eq_zero.mp e1).resolve_left h2
      have f2 : b01 * u + b11 * v = 0 := (mul_eq_zero.mp e2).resolve_left h2
      have g1 : (b00 * b11 - b01 * b01) * u = 0 := by linear_combination b11 * f1 - b01 * f2
      have g2 : (b00 * b11 - b01 * b01) * v = 0 := by linear_combination b00 * f2 - b01 * f1
      have hdet : b00 * b11 - b01 * b01 = 0 := by
        rcases huv with hu | hv
        · exact (mul_eq_zero.mp g1).resolve_right hu
        · exact (mul_eq_zero.mp g2).resolve_right hv
      linear_combination (-4) * hdet
  · intro K _ α β γ δ f
    simp only [binCubicDisc, gl2ActCubic]
    ring
  · intro R _ p q r s
    simp only [binCubicDisc, cubicWithDoubleRoot]
    ring
  · intro δ g h1 h2
    rcases δ with _ | _ | m
    · omega
    · simp [pluckerBound] at *; omega
    · simp only [pluckerBound, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega] at *
      have e : 2 * (m + 1 + 1) + 2 * g - 2 = 2 * m + 2 + 2 * g := by omega
      rw [e]; nlinarith
  · simp only [bertiniMatrixDegreeBound]
    exact Nat.mul_le_mul_left _ (pb_mono h)
  · intro K _ p _ _ x y z
    have hp : (p : K) = 0 := CharP.cast_eq_zero K p
    have h1 : ((p + 1 : ℕ) : K) = 1 := by rw [Nat.cast_add, hp, Nat.cast_one, zero_add]
    refine ⟨by simp only [fermatGrad, h1, one_mul], fun h => ?_, ?_⟩
    · simp only [fermatForm] at *
      have e : ∀ t : K, (t ^ p) ^ (p + 1) = (t ^ (p + 1)) ^ p := fun t => by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [e, e, e, ← add_pow_char, ← add_pow_char, h, zero_pow (Fact.out : p.Prime).ne_zero]
    · have := (Fact.out : p.Prime).two_le
      simp only [pluckerBound, Nat.add_sub_cancel]
      nlinarith
