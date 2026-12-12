-- Upstream: statements/mo-357805.lean (declaration OMA.S_mo_357805.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_357805
import Mathlib

open Set OMA.S_mo_357805

namespace SB357805

lemma lin_of {f g : ℝ → ℝ} {c : ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g 0 s) (hg0 : g 0 = c) :
    ∀ s ∈ Icc (0 : ℝ) 1, f s = f 0 + s * c := by
  have hgc : ∀ s ∈ Icc (0 : ℝ) 1, g s = c := by
    intro s hs
    have := constant_of_has_deriv_right_zero (f := g) (a := 0) (b := 1)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt) s hs
    rw [this, hg0]
  intro s hs
  have key := constant_of_has_deriv_right_zero (f := fun s => f s - s * c) (a := 0) (b := 1)
    (fun x hx => ((hf x hx).continuousAt.sub
      ((continuous_id.mul continuous_const).continuousAt)).continuousWithinAt)
    (fun x hx => by
      have h1 := (hf x (Ico_subset_Icc_self hx)).sub ((hasDerivAt_id x).mul_const c)
      rw [hgc x (Ico_subset_Icc_self hx)] at h1
      simp only [id, one_mul, sub_self] at h1
      exact h1.hasDerivWithinAt) s hs
  simp only [zero_mul, sub_zero] at key
  linarith

lemma part1 (p v : ℝ × ℝ) (hp : 0 < p.2) : InExpDomain p v ↔ 0 < p.2 + v.2 := by
  constructor
  · rintro ⟨x, t, vx, vt, -, ht0, -, hvt0, h⟩
    have hl := lin_of (fun s hs => (h s hs).2.2.1) (fun s hs => (h s hs).2.2.2.2) hvt0
    have h1 := (h 1 ⟨zero_le_one, le_rfl⟩).1
    rw [hl 1 ⟨zero_le_one, le_rfl⟩, ht0] at h1
    linarith
  · intro hv
    refine ⟨fun s => p.1 + s * v.1, fun s => p.2 + s * v.2, fun _ => v.1, fun _ => v.2,
      by simp, by simp, rfl, rfl, fun s hs => ⟨?_, ?_, ?_, hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩
    · show 0 < p.2 + s * v.2
      nlinarith [mul_nonneg hs.1 hv.le, mul_nonneg (sub_nonneg.2 hs.2) hp.le]
    · simpa using ((hasDerivAt_id s).mul_const v.1).const_add p.1
    · simpa using ((hasDerivAt_id s).mul_const v.2).const_add p.2

end SB357805

theorem OMA.solution : type_of% @OMA.S_mo_357805.main := by
  refine ⟨SB357805.part1, ?_, ?_⟩
  · intro p hp r hr
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      have := (SB357805.part1 p (0, -p.2) hp).1 (h (0, -p.2) (by simp; nlinarith))
      simp at this
    · intro hrp v hv
      refine (SB357805.part1 p v hp).2 ?_
      nlinarith [sq_nonneg v.1, sq_nonneg (v.2 + r)]
  · intro r hr
    refine ⟨(0, r / 2), (0, -(r / 2)), by simp; linarith, by simp; nlinarith, ?_⟩
    rw [SB357805.part1 _ _ (by simp; linarith)]
    simp
