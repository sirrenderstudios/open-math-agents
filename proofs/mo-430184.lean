import OMAStatements.S_mo_430184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  have key : ∀ (X : Type) [TopologicalSpace X], ContinuousMap.HomotopyEquiv X (X × ℝ) := by
    intro X _
    exact
    { toFun := ⟨fun x => (x, 0), by fun_prop⟩
      invFun := ⟨Prod.fst, continuous_fst⟩
      left_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id X)⟩
      right_inv := ⟨{ toFun := fun q => (q.2.1, (q.1 : ℝ) * q.2.2)
                      continuous_toFun := by fun_prop
                      map_zero_left := by intro x; simp
                      map_one_left := by intro x; simp }⟩ }
  intro M N _ _ ⟨h⟩
  exact ⟨((key M).trans h.toHomotopyEquiv).trans (key N).symm⟩
