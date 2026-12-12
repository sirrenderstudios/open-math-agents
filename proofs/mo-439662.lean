-- Upstream: statements/mo-439662.lean (declaration OMA.S_mo_439662.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_439662
import Mathlib

open OMA.S_mo_439662

theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  have hd0 : drift 0 = 0 := by simp [drift]
  have hP : ∀ c t, HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
    intro c t
    rcases lt_trichotomy t c with h | rfl | h
    · have e : peanoPos c t = 0 := by simp [peanoPos, h.le]
      rw [e, hd0]
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [peanoPos, le_of_lt (Set.mem_Iio.1 hs)]
    · have e : peanoPos t t = 0 := by simp [peanoPos]
      rw [e, hd0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
      apply HasDerivWithinAt.union
      · apply (hasDerivWithinAt_const t _ (0 : ℝ)).congr
        · intro s hs
          simp [peanoPos, Set.mem_Iic.1 hs]
        · simp [peanoPos]
      · have h2 : HasDerivWithinAt (fun s => (s - t) ^ 2) (2 * (t - t)) (Set.Ici t) t := by
          have h0 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
          simpa using (h0.fun_pow 2).hasDerivWithinAt
        simp only [sub_self, mul_zero] at h2
        apply h2.congr
        · intro s hs
          rcases eq_or_lt_of_le (Set.mem_Ici.1 hs) with h | h
          · subst h; simp [peanoPos]
          · simp [peanoPos, not_le.2 h]
        · simp [peanoPos]
    · have e : peanoPos c t = (t - c) ^ 2 := by simp [peanoPos, not_le.2 h]
      have hp : 0 < t - c := sub_pos.2 h
      have hdr : drift ((t - c) ^ 2) = 2 * (t - c) := by
        simp [drift, pow_pos hp, Real.sqrt_sq hp.le]
      rw [e, hdr]
      have h0 : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
      have := h0.fun_pow 2
      simp only [mul_one, Nat.cast_ofNat] at this
      have := this.congr_of_eventuallyEq (f₁ := peanoPos c) (by
        filter_upwards [Ioi_mem_nhds h] with s hs
        simp [peanoPos, not_le.2 (Set.mem_Ioi.1 hs)])
      exact this.congr_deriv (by norm_num)
  have hodd : ∀ x, drift (-x) = -drift x := by
    intro x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [drift, h, not_lt.2 h.le]
    · simp [drift]
    · simp [drift, h, not_lt.2 h.le]
  refine ⟨fun t => by rw [hd0]; exact hasDerivAt_const t 0, fun c hc => ⟨?_, ?_, hP c, fun t => ?_⟩, ?_, ?_⟩
  · simp [peanoPos, hc]
  · simp [peanoNeg, peanoPos, hc]
  · have : peanoNeg c = fun s => -peanoPos c s := rfl
    rw [this]
    show HasDerivAt (fun s => -peanoPos c s) (drift (-peanoPos c t)) t
    rw [hodd]
    exact HasDerivAt.neg (hP c t)
  · intro c₁ c₂ _ _ hne heq
    rcases lt_or_gt_of_ne hne with h | h
    · have := congrFun heq c₂
      have hp := pow_pos (sub_pos.2 h) 2
      simp only [peanoPos, le_refl, if_true, not_le.2 h, if_false] at this
      linarith
    · have := congrFun heq c₁
      have hp := pow_pos (sub_pos.2 h) 2
      simp only [peanoPos, le_refl, if_true, not_le.2 h, if_false] at this
      linarith
  · intro c₁ c₂ _ _ heq
    have := congrFun heq (max c₁ c₂ + 1)
    have h1 : c₁ < max c₁ c₂ + 1 := by have := le_max_left c₁ c₂; linarith
    have h2 : c₂ < max c₁ c₂ + 1 := by have := le_max_right c₁ c₂; linarith
    simp only [peanoNeg, peanoPos, not_le.2 h1, not_le.2 h2, if_false] at this
    have a1 := pow_pos (sub_pos.2 h1) 2
    have a2 := pow_pos (sub_pos.2 h2) 2
    linarith
