-- Upstream: statements/mo-511033.lean (declaration OMA.S_mo_511033.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_511033
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ hb
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, y0⟩
  have h1 : Filter.Tendsto (fun p : E × F => P (p.1 - x0)) (nhds (x0, y0)) (nhds 0) := by
    have c : Continuous (fun p : E × F => P (p.1 - x0)) := hP.comp (continuous_fst.sub continuous_const)
    simpa [map_zero] using c.tendsto (x0, y0)
  have h2 : Filter.Tendsto (fun p : E × F => Q (p.2 - y0)) (nhds (x0, y0)) (nhds 0) := by
    have c : Continuous (fun p : E × F => Q (p.2 - y0)) := hQ.comp (continuous_snd.sub continuous_const)
    simpa [map_zero] using c.tendsto (x0, y0)
  have key : ∀ p : E × F, ‖b p.1 p.2 - b x0 y0‖ ≤
      P (p.1 - x0) * Q (p.2 - y0) + P (p.1 - x0) * Q y0 + P x0 * Q (p.2 - y0) := by
    rintro ⟨x, y⟩
    have e : b x y - b x0 y0 = b (x - x0) (y - y0) + b (x - x0) y0 + b x0 (y - y0) := by
      simp only [map_sub, LinearMap.sub_apply]; ring
    rw [e]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))) (hb _ _))
  have h3 : Filter.Tendsto (fun p : E × F =>
      P (p.1 - x0) * Q (p.2 - y0) + P (p.1 - x0) * Q y0 + P x0 * Q (p.2 - y0))
      (nhds (x0, y0)) (nhds 0) := by
    simpa using ((h1.mul h2).add (h1.mul_const (Q y0))).add (h2.const_mul (P x0))
  show Filter.Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) key h3
