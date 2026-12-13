import OMAStatements.S_mo_323251
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have key := h (fun x => x) (fun x => x) differentiable_id rfl differentiable_id
    (by simp) (by simp)
  have c1 : OMA.S_mo_323251.covDeriv1 (fun x : ℝ => x) = fun _ => 1 := by
    funext x; simp [OMA.S_mo_323251.covDeriv1]
  have c2 : OMA.S_mo_323251.covDeriv2 (fun x : ℝ => x) (fun x : ℝ => x) = fun x => -x := by
    funext x; simp [OMA.S_mo_323251.covDeriv2, c1]
  simp [OMA.S_mo_323251.covDeriv3, c2] at key
