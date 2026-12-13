-- Upstream: statements/mo-162046.lean (declaration OMA.S_mo_162046.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_162046
import Mathlib

open OMA.S_mo_162046

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ ((4 : ℝ) / 3))
      ((4 / 3) * t ^ ((4 : ℝ) / 3 - 1)) t :=
    fun t => Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have hux : ∀ t s, ux t s = 4 / 3 * t ^ ((4 : ℝ) / 3 - 1) := fun t s =>
    ((hp t).sub_const _).deriv
  have huy : ∀ t s, uy t s = -(4 / 3 * s ^ ((4 : ℝ) / 3 - 1)) := fun t s =>
    ((hp s).const_sub _).deriv
  intro x y hx hy
  have hq : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun t : ℝ => t ^ ((4 : ℝ) / 3 - 1))
      (((4 : ℝ) / 3 - 1) * z ^ ((4 : ℝ) / 3 - 1 - 1)) z :=
    fun z hz => Real.hasDerivAt_rpow_const (Or.inl hz)
  have huxx : uxx x y = 4 / 3 * (((4 : ℝ) / 3 - 1) * x ^ ((4 : ℝ) / 3 - 1 - 1)) := by
    unfold uxx
    simp only [hux]
    exact ((hq x hx.ne').const_mul _).deriv
  have huxy : uxy x y = 0 := by
    unfold uxy
    simp only [hux]
    exact deriv_const _ _
  have huyy : uyy x y = -(4 / 3 * (((4 : ℝ) / 3 - 1) * y ^ ((4 : ℝ) / 3 - 1 - 1))) := by
    unfold uyy
    simp only [huy]
    exact ((hq y hy.ne').const_mul _).neg.deriv
  have e1 : x ^ ((4 : ℝ) / 3 - 1 - 1) = x ^ ((4 : ℝ) / 3 - 1) / x := Real.rpow_sub_one hx.ne' _
  have e2 : y ^ ((4 : ℝ) / 3 - 1 - 1) = y ^ ((4 : ℝ) / 3 - 1) / y := Real.rpow_sub_one hy.ne' _
  have h3 : ∀ z : ℝ, 0 < z → (z ^ ((4 : ℝ) / 3 - 1)) ^ 3 = z := fun z hz => by
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
  rw [huxx, huxy, huyy, hux, huy, e1, e2]
  have ha := h3 x hx
  have hb := h3 y hy
  generalize x ^ ((4 : ℝ) / 3 - 1) = a at *
  generalize y ^ ((4 : ℝ) / 3 - 1) = b at *
  subst ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at hx
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hy
  field_simp
  ring
