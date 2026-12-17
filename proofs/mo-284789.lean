-- Upstream: statements/mo-284789.lean (declaration OMA.S_mo_284789.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_284789
import Mathlib

open OMA.S_mo_284789

namespace OMA.H_mo_284789

theorem t1 : dimerCount 2 2 = 2 := by decide

theorem t2 : dimerCount 2 4 = 5 := by decide

noncomputable def scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Set.Icc (0 : ℝ) a ≃ₜ Set.Icc (0 : ℝ) b where
  toFun x := ⟨b / a * x, by
    obtain ⟨x, h0, h1⟩ := x
    constructor
    · positivity
    · calc b / a * x ≤ b / a * a := by gcongr
        _ = b := by field_simp⟩
  invFun y := ⟨a / b * y, by
    obtain ⟨y, h0, h1⟩ := y
    constructor
    · positivity
    · calc a / b * y ≤ a / b * b := by gcongr
        _ = a := by field_simp⟩
  left_inv x := by
    ext
    simp only
    field_simp
  right_inv y := by
    ext
    simp only
    field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA.H_mo_284789

open OMA.H_mo_284789 in
theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨Homeomorph.prodCongr (Homeomorph.refl _) (scale _ _ (by norm_num) (by norm_num))⟩, ?_⟩
  show dimerCount 2 2 ≠ dimerCount 2 4
  rw [t1, t2]
  decide
