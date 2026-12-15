import OMAStatements.S_mo_246926
import Mathlib

open OMA.S_mo_246926

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  refine ⟨?_, ?_⟩
  · intro G M _ _ _ _ x y S r hS hball hstab g
    by_contra hlt
    push_neg at hlt
    apply hstab g
    intro h hh
    rw [MulAction.mem_stabilizer_iff] at hh ⊢
    have e : dist (g⁻¹ • y) x = dist (g • x) y := by
      calc dist (g⁻¹ • y) x = dist (g • g⁻¹ • y) (g • x) := (dist_smul g _ _).symm
        _ = dist y (g • x) := by rw [smul_inv_smul]
        _ = dist (g • x) y := dist_comm _ _
    have hy : g⁻¹ • y ∈ S := hball (by rw [Metric.mem_ball, e]; exact hlt)
    have hy2 : (g⁻¹ * h * g) • (g⁻¹ • y) ∈ S := by
      have : (g⁻¹ * h * g) • (g⁻¹ • y) = g⁻¹ • y := by simp [mul_smul, hh]
      rw [this]; exact hy
    have hx := hS.2.2 (g⁻¹ * h * g) (g⁻¹ • y) hy hy2
    rw [MulAction.mem_stabilizer_iff] at hx
    calc h • g • x = g • ((g⁻¹ * h * g) • x) := by simp [mul_smul]
      _ = g • x := by rw [hx]
  · rintro ⟨ε, hε, h⟩
    set x : ℂ := ((ε / 4 : ℝ) : ℂ) with hxdef
    have hx : x ≠ 0 := by
      rw [hxdef]; exact_mod_cast (by linarith : ε / 4 ≠ 0)
    obtain ⟨S, ⟨hxS, -, hst⟩, hball⟩ := h x hx
    let g : Circle := Circle.exp Real.pi
    have hg : (g : ℂ) = -1 := by simp [g, Circle.coe_exp, Complex.exp_pi_mul_I]
    have hgx : g • x = -x := by
      rw [Circle.smul_def, hg]; ring
    have hgS : g • x ∈ S := by
      apply hball
      rw [Metric.mem_ball, hgx, Complex.dist_eq]
      have : -x - x = ((-(ε / 2) : ℝ) : ℂ) := by rw [hxdef]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hstab := hst g x hxS hgS
    rw [MulAction.mem_stabilizer_iff, hgx] at hstab
    apply hx
    have : (2 : ℂ) * x = 0 := by linear_combination -hstab
    simpa using this
