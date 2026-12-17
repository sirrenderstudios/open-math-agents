-- Upstream: statements/mo-466032.lean (declaration OMA.S_mo_466032.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_466032
import Mathlib

open OMA.S_mo_466032

namespace OMA.H_mo_466032

theorem meas3 (f : G → G → G → Coeff) : BorelThree f := by
  unfold BorelThree
  exact measurable_of_countable _

theorem meas2 (f : G → G → Coeff) : BorelTwo f := by
  unfold BorelTwo
  exact measurable_of_countable _

theorem hh : halfPeriod + halfPeriod = 0 := by
  unfold halfPeriod
  rw [← AddCircle.coe_add]
  norm_num

theorem hne : halfPeriod ≠ 0 := by
  unfold halfPeriod
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem two_torsion (t : Coeff) (ht : t + t = 0) : t = 0 ∨ t = halfPeriod := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at ht
    obtain ⟨n, hn⟩ := ht
    simp only [zsmul_eq_mul, mul_one] at hn
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨m, ?_⟩
      push_cast at hn
      simp only [zsmul_eq_mul, mul_one]
      linarith
    · right
      unfold halfPeriod
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨m, ?_⟩
      push_cast at hn
      simp only [zsmul_eq_mul, mul_one]
      linarith

theorem cases2 (x : G) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem h11 : (1 : G) + 1 = 0 := rfl

end OMA.H_mo_466032

open OMA.H_mo_466032 in
theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  refine ⟨meas3 _, ?_, ?_, ?_⟩
  · intro a b c d
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
      rcases cases2 c with rfl | rfl <;> rcases cases2 d with rfl | rfl <;>
      simp [generator, hh, h11]
  · rintro ⟨f, -, hf⟩
    have e1 : halfPeriod = f 1 1 - f 0 1 + f 1 0 - f 1 1 := by
      rw [show halfPeriod = generator 1 1 1 by simp [generator]]
      exact hf 1 1 1
    have e2 : (0 : Coeff) = f 0 0 - f 1 0 + f 1 0 - f 1 0 := by
      rw [show (0 : Coeff) = generator 1 0 0 by simp [generator]]
      exact hf 1 0 0
    have e3 : (0 : Coeff) = f 0 1 - f 0 1 + f 0 1 - f 0 0 := by
      rw [show (0 : Coeff) = generator 0 0 1 by simp [generator]]
      exact hf 0 0 1
    apply hne
    calc halfPeriod = (f 1 1 - f 0 1 + f 1 0 - f 1 1) + (f 0 0 - f 1 0 + f 1 0 - f 1 0) +
          (f 0 1 - f 0 1 + f 0 1 - f 0 0) := by rw [← e1, ← e2, ← e3, add_zero, add_zero]
      _ = 0 := by abel
  · intro w _ hw
    have e0000 : w 0 0 0 - w 0 0 0 + w 0 0 0 - w 0 0 0 + w 0 0 0 = 0 := hw 0 0 0 0
    have e0010 : w 0 1 0 - w 0 1 0 + w 0 1 0 - w 0 0 1 + w 0 0 1 = 0 := hw 0 0 1 0
    have e0011 : w 0 1 1 - w 0 1 1 + w 0 1 1 - w 0 0 0 + w 0 0 1 = 0 := hw 0 0 1 1
    have e1001 : w 0 0 1 - w 1 0 1 + w 1 0 1 - w 1 0 1 + w 1 0 0 = 0 := hw 1 0 0 1
    have e1100 : w 1 0 0 - w 0 0 0 + w 1 1 0 - w 1 1 0 + w 1 1 0 = 0 := hw 1 1 0 0
    have e1111 : w 1 1 1 - w 0 1 1 + w 1 0 1 - w 1 1 0 + w 1 1 1 = 0 := hw 1 1 1 1
    have r000 : w 0 0 0 = 0 := by rw [← e0000]; abel
    have r010 : w 0 1 0 = 0 := by rw [← e0010]; abel
    have r011 : w 0 1 1 = -w 0 0 1 := by
      rw [eq_neg_iff_add_eq_zero, ← e0011, r000]; abel
    have r101 : w 1 0 1 = w 0 0 1 + w 1 0 0 := by
      rw [← sub_eq_zero, show w 1 0 1 - (w 0 0 1 + w 1 0 0) =
        -(w 0 0 1 - w 1 0 1 + w 1 0 1 - w 1 0 1 + w 1 0 0) by abel, e1001, neg_zero]
    have r110 : w 1 1 0 = -w 1 0 0 := by
      rw [eq_neg_iff_add_eq_zero, ← e1100, r000]; abel
    have r111 : (w 1 1 1 + w 1 0 0 + w 0 0 1) + (w 1 1 1 + w 1 0 0 + w 0 0 1) = 0 := by
      rw [← e1111, r011, r101, r110]; abel
    let f : G → G → Coeff := fun a b =>
      if a = 0 ∧ b = 1 then w 0 0 1 else if a = 1 ∧ b = 0 then -w 1 0 0 else 0
    rcases two_torsion _ r111 with ht | ht
    · refine ⟨0, f, meas2 _, ?_⟩
      intro a b c
      rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
        rcases cases2 c with rfl | rfl <;>
        simp [generator, deltaTwo, f, h11, r000, r010, r011, r101, r110]
      rw [← sub_eq_zero, ← ht]; abel
    · refine ⟨1, f, meas2 _, ?_⟩
      intro a b c
      rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;>
        rcases cases2 c with rfl | rfl <;>
        simp [generator, deltaTwo, f, h11, r000, r010, r011, r101, r110]
      rw [← sub_eq_zero, ← ht]; abel
