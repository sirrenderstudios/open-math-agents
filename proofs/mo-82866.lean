-- Upstream: statements/mo-82866.lean (declaration OMA.S_mo_82866.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_82866
import Mathlib

open OMA.S_mo_82866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82866.main) := by
  intro h
  have hS : IsSignature (fun _ : Fin 1 => (1 : ℝ)) := fun _ => Or.inl rfl
  have hθ : IsHomogeneous 0 (fun I : Finset (Fin 1) => if I.card = 0 then (1 : ℝ) else 0) := by
    intro I hI; simp [hI]
  have hω : IsHomogeneous 1 (fun I : Finset (Fin 1) => if I.card = 1 then (1 : ℝ) else 0) := by
    intro I hI; simp [hI]
  have := congrFun (h 1 1 0 1 _ _ _ _ hS hS hθ hω) {0}
  have c1 : ({0} : Finset (Fin (1 + 1)))ᶜ = {1} := by decide
  have c2 : invCount ({1} : Finset (Fin (1 + 1))) {0} = 1 := by decide
  have c3 : leftPart (m := 1) (n := 1) {1} = ∅ := by decide
  have c4 : rightPart (m := 1) (n := 1) {1} = {0} := by decide
  have c5 : leftPart (m := 1) (n := 1) {0} = {0} := by decide
  have c6 : rightPart (m := 1) (n := 1) {0} = ∅ := by decide
  have c7 : (({0} : Finset (Fin 1))ᶜ) = ∅ := by decide
  have c8 : ((∅ : Finset (Fin 1))ᶜ) = {0} := by decide
  have c9 : invCount (∅ : Finset (Fin 1)) {0} = 0 := by decide
  have c10 : invCount ({0} : Finset (Fin 1)) ∅ = 0 := by decide
  simp only [hodgeStar, prodWedge, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] at this
  have c11 : ∀ i : Fin (1 + 1), Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin 1 => (1 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) i = 1 := by
    intro i
    fin_cases i <;> rfl
  norm_num [Fin.append, c11] at this
