import OMAStatements.S_mo_306825
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, -, h⟩
  have hd : deriv OMA.S_mo_306825.pseudosphereRadius u = -Real.exp (-u) := by
    have : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have h' := this.deriv
    simp only [mul_neg, mul_one] at h'
    exact h'
  have hpos : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
  unfold OMA.S_mo_306825.parallelGeodesicCurvature at h
  rw [hd] at h
  unfold OMA.S_mo_306825.pseudosphereRadius at h
  rw [neg_neg, div_self hpos] at h
  exact one_ne_zero h
