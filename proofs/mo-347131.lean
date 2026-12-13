import OMAStatements.S_mo_347131
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro h
  have h' := h 1 one_ne_zero ENNReal.one_ne_top
  simp only at h'
  obtain ⟨C, hC, hu⟩ := h'
  have key := hu (fun _ => 1) (by intro x _; simp)
  have hvol : volume (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)) = 1 := by
    rw [Real.volume_pi_Ioo]; simp
  simp [eLpNorm_one_eq_lintegral_enorm, hvol] at key
