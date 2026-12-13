-- Upstream: statements/mo-260421.lean (declaration OMA.S_mo_260421.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_260421
import Mathlib

open OMA.S_mo_260421

theorem OMA.solution : type_of% @OMA.S_mo_260421.main := by
  intro V _ _ H h1 h2 h3
  have hs : ∀ (a : ℂ) (u v : V), H u (a • v) = star a * H u v := by
    intro a u v
    rw [h3 (a • v) u, h1, star_mul', ← h3 v u]
  have ha : ∀ u v₁ v₂ : V, H u (v₁ + v₂) = H u v₁ + H u v₂ := by
    intro u v₁ v₂
    rw [h3 (v₁ + v₂) u, h2, star_add, ← h3 v₁ u, ← h3 v₂ u]
  intro E
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    show (H u u).im = 0
    have := congrArg Complex.im (h3 u u)
    simp at this
    linarith
  · intro u v
    show (H v u).im = -(H u v).im
    have := congrArg Complex.im (h3 u v)
    simpa using this
  · intro r u v
    show (H ((r : ℂ) • u) v).im = r * (H u v).im
    rw [h1]
    simp
  · intro u₁ u₂ v
    show (H (u₁ + u₂) v).im = (H u₁ v).im + (H u₂ v).im
    simp [h2]
  · intro r u v
    show (H u ((r : ℂ) • v)).im = r * (H u v).im
    rw [hs]
    simp
  · intro u v₁ v₂
    show (H u (v₁ + v₂)).im = (H u v₁).im + (H u v₂).im
    simp [ha]
  · intro u v
    show H u v = (((H (Complex.I • u) v).im : ℝ) : ℂ) + Complex.I * (((H u v).im : ℝ) : ℂ)
    rw [h1]
    apply Complex.ext <;> simp
