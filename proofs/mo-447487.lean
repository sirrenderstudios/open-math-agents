import OMAStatements.S_mo_447487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hreg
  refine ⟨?_, fun μ x hx h => ?_⟩
  · funext v
    rw [show (fun _ : V => (1 : ℝ)) = Function.const V 1 from rfl,
      SimpleGraph.adjMatrix_mulVec_const_apply, hreg.degree_eq v]
    simp
  · obtain ⟨u0, hu0⟩ := Function.ne_iff.1 hx
    have hu0' : x u0 ≠ 0 := hu0
    obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun u => |x u|)
      ⟨u0, Finset.mem_univ _⟩
    have hpos : 0 < |x v| := lt_of_lt_of_le (abs_pos.2 hu0') (hv u0 (Finset.mem_univ _))
    have hv' := congrFun h v
    rw [SimpleGraph.adjMatrix_mulVec_apply] at hv'
    have hv'' : ∑ u ∈ G.neighborFinset v, x u = μ * x v := by rw [hv']; rfl
    have h1 : |μ| * |x v| ≤ d * |x v| := by
      rw [← abs_mul, ← hv'']
      calc |∑ u ∈ G.neighborFinset v, x u| ≤ ∑ u ∈ G.neighborFinset v, |x u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ G.neighborFinset v, |x v| :=
            Finset.sum_le_sum fun u _ => hv u (Finset.mem_univ _)
        _ = d * |x v| := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq,
              nsmul_eq_mul]
    exact le_of_mul_le_mul_right h1 hpos
