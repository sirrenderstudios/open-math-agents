import OMAStatements.S_mo_368266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  intro n g
  have h1 : g.1 * g.1.conjTranspose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 g.2
    rwa [Matrix.star_eq_conjTranspose] at this
  have h2 : g.1.conjTranspose * g.1 = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 g.2
    rwa [Matrix.star_eq_conjTranspose] at this
  refine ⟨h1, h2, ⟨⟨g.1, g.1.conjTranspose, h1, h2⟩, rfl⟩, ?_⟩
  have hd : g.1.det * star g.1.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h1, Matrix.det_one]
  have h3 : (‖g.1.det‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.mul_conj' g.1.det]; exact hd
  have h4 : ‖g.1.det‖ ^ 2 = 1 := by exact_mod_cast h3
  nlinarith [norm_nonneg g.1.det]
