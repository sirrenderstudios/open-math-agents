-- Upstream: statements/mo-319341.lean (declaration OMA.S_mo_319341.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_319341
import Mathlib

open OMA.S_mo_319341

theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro lam hlam
  have hp : ∀ k, 0 < 1 + lam k := fun k => by linarith [hlam k]
  have key : ∀ (s : ℝ) (u : ℕ → ℝ) (k : ℕ),
      sobolevInner lam s u (spectralBasis lam s k) = (1 + lam k) ^ (s / 2) * u k := by
    intro s u k
    simp only [sobolevInner, spectralBasis]
    rw [tsum_eq_single k (fun j hj => by simp [hj]), if_pos rfl, mul_comm (u k), ← mul_assoc,
      ← Real.rpow_add (hp k), show s + -s / 2 = s / 2 by ring]
  refine ⟨fun s j k => ?_, fun s u => ⟨key s u, ?_, fun h => ?_⟩, fun s₁ s₂ k j => ?_⟩
  · rw [key]
    simp only [spectralBasis]
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, if_pos rfl, ← Real.rpow_add (hp j), show s / 2 + -s / 2 = (0:ℝ) by ring,
        Real.rpow_zero]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  · simp only [key]
    unfold sobolevInner
    congr 1; funext k
    rw [mul_pow, ← Real.rpow_mul_natCast (hp k).le, show s / 2 * ((2:ℕ):ℝ) = s by push_cast; ring]
    ring
  · funext k
    have := h k
    rw [key] at this
    exact (mul_eq_zero.mp this).resolve_left (Real.rpow_pos_of_pos (hp k) _).ne'
  · simp only [spectralBasis]
    split_ifs with h
    · subst h; rw [← Real.rpow_add (hp _)]; congr 1; ring
    · simp
