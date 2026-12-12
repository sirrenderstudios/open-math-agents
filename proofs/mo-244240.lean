-- Upstream: statements/mo-244240.lean (declaration OMA.S_mo_244240.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_244240
import Mathlib

open OMA.S_mo_244240

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  have hl2 : 0 < l ^ 2 := by positivity
  have hc : 0 < l ^ 2 / 2 := by positivity
  constructor
  · intro hcpt
    by_contra hE
    push_neg at hE
    obtain ⟨B, hB⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ × ℝ × ℝ)).mp hcpt.isBounded
    set R : ℝ := max B (l ^ 2) + 1 with hR
    have hR1 : B < R := by have := le_max_left B (l ^ 2); linarith
    have hR2 : l ^ 2 < R := by have := le_max_right B (l ^ 2); linarith
    have hRpos : 0 < R := by linarith
    have hs : 0 ≤ 2 * E + 2 / R - l ^ 2 / R ^ 2 := by
      have : l ^ 2 / R ^ 2 ≤ 2 / R := by
        rw [div_le_div_iff₀ (by positivity) hRpos]; nlinarith
      linarith
    have hmem : (R, (0 : ℝ), Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R) ∈ levelSet E l := by
      rw [levelSet, Set.mem_setOf_eq]
      refine ⟨Or.inl hRpos.ne', ?_, ?_⟩
      · rw [Real.sq_sqrt hs]
        have e0 : R ^ 2 + (0 : ℝ) ^ 2 = R ^ 2 := by ring
        rw [e0, Real.sqrt_sq hRpos.le]
        field_simp
        ring
      · field_simp
        ring
    have hb := hB hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h1 := norm_fst_le (R, (0 : ℝ), Real.sqrt (2 * E + 2 / R - l ^ 2 / R ^ 2), l / R)
    rw [Real.norm_eq_abs, abs_of_pos hRpos] at h1
    linarith
  · intro hE
    have bounds : ∀ z ∈ levelSet E l, l ^ 2 / 2 < Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ∧
        z.1 ^ 2 + z.2.1 ^ 2 ≤ (-1 / E) ^ 2 ∧
        z.2.2.1 ^ 2 + z.2.2.2 ^ 2 ≤ 2 * (1 / (l ^ 2 / 2)) := by
      rintro ⟨q1, q2, p1, p2⟩ ⟨hq, hen, hmo⟩
      have hr : 0 < q1 ^ 2 + q2 ^ 2 := by rcases hq with h | h <;> positivity
      have hρpos : 0 < Real.sqrt (q1 ^ 2 + q2 ^ 2) := Real.sqrt_pos.mpr hr
      have hρsq : Real.sqrt (q1 ^ 2 + q2 ^ 2) ^ 2 = q1 ^ 2 + q2 ^ 2 := Real.sq_sqrt hr.le
      generalize Real.sqrt (q1 ^ 2 + q2 ^ 2) = ρ at hρpos hρsq hen ⊢
      have hP : p1 ^ 2 + p2 ^ 2 = 2 * E + 2 * (1 / ρ) := by linarith
      have hlag : l ^ 2 ≤ (q1 ^ 2 + q2 ^ 2) * (p1 ^ 2 + p2 ^ 2) := by
        rw [← hmo]; nlinarith [sq_nonneg (q1 * p1 + q2 * p2)]
      rw [← hρsq, hP] at hlag
      have hexp : ρ ^ 2 * (2 * E + 2 * (1 / ρ)) = 2 * (E * ρ ^ 2) + 2 * ρ := by
        field_simp
      rw [hexp] at hlag
      have hneg : E * ρ ^ 2 < 0 := mul_neg_of_neg_of_pos hE (pow_pos hρpos 2)
      have h1 : l ^ 2 / 2 < ρ := by linarith
      have hPnn : 0 ≤ 2 * E + 2 * (1 / ρ) := by rw [← hP]; positivity
      have hm : ρ * (2 * E + 2 * (1 / ρ)) = 2 * (ρ * E) + 2 := by field_simp
      have h2 : ρ ≤ -1 / E := by
        rw [le_div_iff_of_neg hE]
        nlinarith [mul_nonneg hρpos.le hPnn]
      refine ⟨h1, ?_, ?_⟩
      · rw [← hρsq]
        exact pow_le_pow_left₀ hρpos.le h2 2
      · rw [hP]
        have := one_div_lt_one_div_of_lt hc h1
        linarith
    have heq : levelSet E l = {z : ℝ × ℝ × ℝ × ℝ | l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) ∧
        (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / max (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)) (l ^ 2 / 2) = E ∧
        z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l} := by
      ext z
      constructor
      · intro hz
        have hb := (bounds z hz).1
        obtain ⟨_, hen, hmo⟩ := hz
        refine ⟨hb.le, ?_, hmo⟩
        rw [max_eq_left hb.le]; exact hen
      · rintro ⟨hb, hen, hmo⟩
        rw [max_eq_left hb] at hen
        refine ⟨?_, hen, hmo⟩
        by_contra hcon
        push_neg at hcon
        have e0 : Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) = 0 := by rw [hcon.1, hcon.2]; simp
        rw [e0] at hb
        linarith
    rw [heq]
    apply Metric.isCompact_of_isClosed_isBounded
    · simp only [Set.setOf_and]
      apply IsClosed.inter
      · exact isClosed_le continuous_const (by fun_prop)
      apply IsClosed.inter
      · refine isClosed_eq ?_ continuous_const
        apply Continuous.sub (by fun_prop)
        apply Continuous.div continuous_const (by fun_prop)
        intro z; exact (lt_of_lt_of_le hc (le_max_right _ _)).ne'
      · exact isClosed_eq (by fun_prop) continuous_const
    · rw [← heq, Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ × ℝ × ℝ)]
      refine ⟨1 + (-1 / E) ^ 2 + 2 * (1 / (l ^ 2 / 2)), fun z hz => ?_⟩
      obtain ⟨_, h2, h3⟩ := bounds z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have k : ∀ x : ℝ, |x| ≤ 1 + x ^ 2 := fun x => by
        nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1)]
      have hE2 : 0 ≤ (-1 / E) ^ 2 := by positivity
      have hl4 : 0 ≤ 2 * (1 / (l ^ 2 / 2)) := by positivity
      obtain ⟨q1, q2, p1, p2⟩ := z
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [k q1, k q2, k p1, k p2, sq_nonneg q1, sq_nonneg q2, sq_nonneg p1, sq_nonneg p2]
