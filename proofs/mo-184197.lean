-- Upstream: statements/mo-184197.lean (declaration OMA.S_mo_184197.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_184197
import Mathlib

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
open OMA.S_mo_184197

theorem OMA.solution : type_of% @OMA.S_mo_184197.main := by
  intro Ω _ P _ C hC hG t ht hT
  have hDm : MeasurableSet {x : ℝ | 1 ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hc : gaussianReal 0 1 {x : ℝ | 1 ≤ |x|} ≠ 0 := by
    intro h0
    have h1 : volume {x : ℝ | 1 ≤ |x|} = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    have h2 : Set.Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx =>
      le_trans (Set.mem_Ici.mp hx) (le_abs_self x)
    have := measure_mono_null h2 h1
    simp at this
  have hev : (fun s => P {ω | (1 : ENNReal) ≤ edist (C s ω) (C t ω)}) =ᶠ[𝓝[Ioi t] t]
      fun _ => gaussianReal 0 1 {x : ℝ | 1 ≤ |x|} := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : t < s := hs
    have hmeas : Measurable (fun ω => C s ω - C t ω) := (hC s).sub (hC t)
    rw [← hG t s ht (by linarith) (ne_of_lt hs'), Measure.map_apply hmeas hDm]
    congr 1
    ext ω
    simp [edist_dist, Real.dist_eq]
  exact hc (tendsto_const_nhds_iff.mp ((hT 1 one_pos).congr' hev))
