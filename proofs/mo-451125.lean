-- Upstream: statements/mo-451125.lean (declaration OMA.S_mo_451125.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_451125
import Mathlib

open OMA.S_mo_451125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro H
  obtain ⟨h, _, _, hlift⟩ := H 1 (by simp)
  let z0 : DelignePoints := (-1, 1)
  obtain ⟨c, hc⟩ := hlift z0
  have hmap : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmap, Matrix.mul_one, Matrix.one_mul] at hc
  have hR : rotationRep z0 = !![0, -Complex.I; Complex.I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationRep, z0] <;> ring
  rw [hR] at hc
  have hsq : z0 * z0 = 1 := by
    simp [z0]
  have hM : (h z0 : Matrix (Fin 2) (Fin 2) ℂ) * (h z0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have h1 := h.map_mul z0 z0
    rw [hsq, map_one] at h1
    have := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
      (x : Matrix (Fin 2) (Fin 2) ℂ)) h1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at this
    exact this.symm
  have hdet : (h z0 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (h z0).2
  rw [hc] at hM hdet
  have e1 := congrFun (congrFun hM 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at e1 hdet
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have : (c : ℂ) * c = 1 := by linear_combination e1 + (c : ℂ) ^ 2 * hI
  have h2 : (c : ℂ) * c = -1 := by linear_combination -hdet + (c : ℂ) ^ 2 * hI
  have h3 : (1 : ℂ) = -1 := this.symm.trans h2
  norm_num at h3
