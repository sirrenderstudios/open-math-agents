-- Upstream: statements/mo-207853.lean (declaration OMA.S_mo_207853.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_207853
import Mathlib


open OMA.S_mo_207853

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ hadj lap
  have hlap : ∀ x, lap x = d (δ x) + δ (d x) := fun x => rfl
  have hadj' : ∀ x y, inner ℂ x (d y) = inner ℂ (δ x) y := fun x y => by
    have := congrArg (starRingEnd ℂ) (hadj y x)
    simpa [inner_conj_symm] using this
  have key : ∀ x y, inner ℂ (lap x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := fun x y => by
    rw [hlap, inner_add_left, hadj (δ x) y, ← hadj' (d x) y]
  have key2 : ∀ x y, inner ℂ x (lap y) = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := fun x y => by
    rw [hlap, inner_add_right, hadj' x (δ y), ← hadj x (d y)]
  have hn : ∀ v : H, (inner ℂ v v).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hq : ∀ x, (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := fun x => by
    rw [key, Complex.add_re, hn, hn]
  refine ⟨fun x y => by rw [key, key2], fun x => ⟨hq x, by rw [hq]; positivity⟩, fun x => ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [hlap, h1, h2]; simp⟩⟩
  have h0 := hq x
  rw [h, inner_zero_left, Complex.zero_re] at h0
  have a1 : ‖δ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖d x‖]
  have a2 : ‖d x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖d x‖]
  exact ⟨by simpa using a2, by simpa using a1⟩
