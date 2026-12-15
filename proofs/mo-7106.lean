import OMAStatements.S_mo_7106
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Complex.isCoveringMap_exp.isLocalHomeomorph
    have h2 : IsLocalHomeomorph (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) :=
      (IsOpen.isOpenEmbedding_subtypeVal (s := {z : ℂ | z ≠ 0}) isOpen_ne).isLocalHomeomorph
    exact h2.comp h1
  · intro w
    have hc0 : exp w ≠ 0 := exp_ne_zero w
    have mem0 : ∀ z, z / exp w ∈ slitPlane → z ≠ 0 := by
      intro z hz h0
      rw [h0, zero_div] at hz
      exact zero_notMem_slitPlane hz
    refine ⟨{z | z / exp w ∈ slitPlane}, fun z => w + log (z / exp w),
      isOpen_slitPlane.preimage (continuous_id.div_const _), by simp [hc0], by simp [hc0], ?_, ?_⟩
    · intro z hz
      have hz' : z / exp w ∈ slitPlane := hz
      simp only
      rw [exp_add, exp_log (slitPlane_ne_zero hz')]
      field_simp
    · intro z hz
      have hz' : z / exp w ∈ slitPlane := hz
      have hz0 := mem0 z hz'
      have hd : HasDerivAt (fun z => w + log (z / exp w)) z⁻¹ z := by
        have h1 := ((hasDerivAt_id z).div_const (exp w)).clog hz'
        try simp only [id_eq, id] at h1
        have hval : 1 / exp w / (z / exp w) = z⁻¹ := by
          first
            | rw [div_div_div_cancel_right₀ hc0, one_div]
            | field_simp
            | (field_simp; ring)
        rw [hval] at h1
        exact h1.const_add w
      exact ⟨hd, by rw [hd.deriv]; field_simp⟩
  · intro w
    refine ⟨w + 2 * Real.pi * I, ?_, ?_⟩
    · intro h
      have : (2 * Real.pi * I : ℂ) = 0 := by linear_combination h
      simp [Real.pi_ne_zero, I_ne_zero] at this
    · rw [exp_add, exp_two_pi_mul_I, mul_one]
