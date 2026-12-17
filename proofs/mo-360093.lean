-- Upstream: statements/mo-360093.lean (declaration OMA.S_mo_360093.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_360093
import Mathlib

open OMA.S_mo_360093

namespace OMA.H_mo_360093

noncomputable def g (s : ℝ) : ℝ → ℝ × ℝ := fun t => (t, t ^ 2 + s * t)

theorem hd (s t : ℝ) : HasDerivAt (g s) ((1 : ℝ), 2 * t + s) t := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 + s * x) (2 * t + s) t :=
    ((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul s)).congr_deriv (by norm_num)
  exact (hasDerivAt_id' t).prodMk h2

theorem dg (s : ℝ) : deriv (g s) = fun t => ((1 : ℝ), 2 * t + s) := by
  funext t; exact (hd s t).deriv

theorem ddg (s t : ℝ) : deriv (deriv (g s)) t = ((0 : ℝ), (2 : ℝ)) := by
  rw [dg]
  have h1 := hasDerivAt_const t (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 2 * x + s) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const s
  exact (h1.prodMk h2).deriv

theorem var_eq (s : ℝ) : variation (g 0) (fun t => ((0 : ℝ), t)) s = g s := by
  funext t
  simp [variation, g]

theorem curv (s : ℝ) : curvatureSq (g s) 0 = 4 / (1 + s ^ 2) ^ 3 := by
  simp only [curvatureSq]
  rw [ddg, dg]
  norm_num

end OMA.H_mo_360093

open OMA.H_mo_360093 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro h
  have hJ : ∀ t, deriv (deriv (fun t : ℝ => ((0 : ℝ), t))) t = 0 := by
    intro t
    have : deriv (fun t : ℝ => ((0 : ℝ), t)) = fun _ => ((0 : ℝ), (1 : ℝ)) := by
      funext u
      exact ((hasDerivAt_const u (0 : ℝ)).prodMk (hasDerivAt_id u)).deriv
    rw [this]
    simp
  have hreg : ∀ s, Regular (g s) := by
    intro s t
    rw [dg]
    simp
  obtain ⟨ε, hε, hall⟩ := h (g 0) (fun t => ((0 : ℝ), t))
    ((contDiff_id.prodMk ((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id))))
    (contDiff_const.prodMk contDiff_id) (hreg 0) ⟨0, by rw [ddg]; simp⟩ hJ
  have hs : |ε / 2| < ε := by
    rw [abs_of_pos (by linarith)]; linarith
  have := hall (ε / 2) hs (by rw [var_eq]; exact hreg _) 0
  rw [var_eq, curv, curv] at this
  have hpos : 0 < (ε / 2) ^ 2 := by positivity
  have h1 : 1 < (1 + (ε / 2) ^ 2) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
  have h2 : 4 / (1 + (ε / 2) ^ 2) ^ 3 < 4 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  norm_num at this h2
  linarith
