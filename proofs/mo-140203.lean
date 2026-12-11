-- Upstream: statements/mo-140203.lean (declaration OMA.S_mo_140203.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_140203
import Mathlib

open OMA.S_mo_140203

theorem OMA.solution : type_of% @OMA.S_mo_140203.main := by
  have hGL : ∀ g : Rat × Rat, 0 < sqNorm2 g →
      dot2 g (dualNormal g) = 1 ∧ gelfandLeray g (sympJ g) = -1 := by
    intro g hg
    have hs : sqNorm2 g = g.1 * g.1 + g.2 * g.2 := rfl
    have hne : g.1 * g.1 + g.2 * g.2 ≠ 0 := by rw [← hs]; exact hg.ne'
    have hd : sqNorm2 g / sqNorm2 g = 1 := div_self hg.ne'
    constructor
    · simp only [dot2, dualNormal]
      rw [← hd, hs]
      ring
    · simp only [gelfandLeray, omega2, dualNormal, sympJ]
      rw [show (-1 : ℚ) = -(sqNorm2 g / sqNorm2 g) by rw [hd], hs]
      ring
  have hpos : ∀ a b q p : Rat, 0 < a → 0 < b → (q ≠ 0 ∨ p ≠ 0) → 0 < sqNorm2 (oscGrad a b q p) := by
    intro a b q p ha hb hqp
    simp only [sqNorm2, dot2, oscGrad]
    rcases hqp with h | h
    · have : 0 < a * q * (a * q) := by
        have : a * q ≠ 0 := mul_ne_zero ha.ne' h
        exact mul_self_pos.mpr this
      nlinarith [mul_self_nonneg (b * p)]
    · have : 0 < b * p * (b * p) := by
        have : b * p ≠ 0 := mul_ne_zero hb.ne' h
        exact mul_self_pos.mpr this
      nlinarith [mul_self_nonneg (a * q)]
  refine ⟨⟨fun n hn => by omega, fun u v => ⟨by simp [omega2]; ring, by simp [omega2]; ring⟩,
    fun u v => ⟨by simp [omega4]; ring, by simp [omega4]; ring⟩,
    fun g => by simp [dot2, sympJ]; ring⟩, ⟨hGL, ?_⟩, ⟨?_, ?_⟩⟩
  · intro dS dE nm c hn hc
    constructor
    · ring
    · field_simp
  · intro a b q p ha hb hqp
    refine ⟨hpos a b q p ha hb hqp, by simp [dot2, sympJ]; ring, (hGL _ (hpos a b q p ha hb hqp)).2⟩
  · refine ⟨by norm_num [oscH], by norm_num [oscH], by norm_num [sqNorm2, dot2, oscGrad],
      by norm_num [sqNorm2, dot2, oscGrad], (hGL _ (by norm_num [sqNorm2, dot2, oscGrad])).2,
      (hGL _ (by norm_num [sqNorm2, dot2, oscGrad])).2⟩
