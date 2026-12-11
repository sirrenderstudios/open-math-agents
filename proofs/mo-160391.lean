-- Upstream: statements/mo-160391.lean (declaration OMA.S_mo_160391.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_160391
import Mathlib

open OMA.S_mo_160391 Filter Topology

namespace SB160391

lemma key (ε : ℝ) (n : ℕ) (z : ℂ) (hz : z ∈ sector) :
    Real.exp (ε * ‖z‖) * ‖Complex.exp (-(z ^ 2) - (n : ℂ) * (z + 1))‖ ≤ Real.exp (ε ^ 2 - n) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hz' : ‖z‖ < 5 / 4 * z.re := hz
  have hre : (-(z ^ 2) - (n : ℂ) * (z + 1)).re = -(z.re ^ 2 - z.im ^ 2) - n * (z.re + 1) := by
    simp [sq]
  rw [hre]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hx : 0 < z.re := by linarith
  have h1 : ‖z‖ ^ 2 < 25 / 16 * z.re ^ 2 := by nlinarith
  have h2 : 7 / 25 * ‖z‖ ^ 2 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have h3 : ε * ‖z‖ - 7 / 25 * ‖z‖ ^ 2 ≤ ε ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ - 25 / 14 * ε), sq_nonneg ε]
  have h4 : 0 ≤ (n : ℝ) * z.re := by positivity
  nlinarith

end SB160391

open SB160391 in
theorem OMA.solution : type_of% @OMA.S_mo_160391.main := by
  rintro ⟨L, hcont, heval⟩
  let F : ℕ → ℂ → ℂ := fun n z => Complex.exp (-(z ^ 2) - (n : ℂ) * (z + 1))
  have hF : ∀ n, Differentiable ℂ (F n) := fun n => by
    simp only [F]; fun_prop
  let f : ℕ → SectorTest := fun n =>
    { value := fun z => F n z
      holomorphic := ⟨F n, (hF n).differentiableOn, fun _ => rfl⟩
      rapid := fun ε _ => ⟨Real.exp (ε ^ 2 - n), fun z => key ε n z z.2⟩ }
  have hv : VanishesInDecay f := by
    intro ε _ δ hδ
    refine Filter.eventually_atTop.2 ⟨⌈ε ^ 2 - Real.log δ⌉₊ + 1, fun n hn z => ?_⟩
    refine lt_of_le_of_lt (key ε n z z.2) ?_
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.2
    have h1 := Nat.le_ceil (ε ^ 2 - Real.log δ)
    have h2 : ((⌈ε ^ 2 - Real.log δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hL : ∀ n, L (f n) = Complex.exp (-1) := fun n => by
    rw [heval (F n) (f n) (hF n) (fun _ => rfl)]
    simp [F]
  have ht := hcont f hv
  simp only [hL] at ht
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique tendsto_const_nhds ht)
