-- Upstream: statements/mo-119215.lean (declaration OMA.S_mo_119215.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_119215
import Mathlib

open OMA.S_mo_119215

theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  constructor
  · intro h i j
    by_contra hij
    have hne : i ≠ j := fun e => hij (e ▸ rfl)
    have hroot : ∀ t : k, t ≠ 0 → t ^ a i = t ^ a j := by
      intro t ht
      have h1 := h t ht (fun l => if l = i ∨ l = j then 1 else 0)
        (fun l => if l = i then 1 else if l = j then -1 else 0) (by
          rw [Fintype.sum_eq_add i j hne (fun x hx => by simp [hx.1, hx.2])]
          simp [hne, hne.symm])
      rw [Fintype.sum_eq_add i j hne (fun x hx => by simp [hx.1, hx.2])] at h1
      simp [hne, hne.symm] at h1
      exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
    have hp : (Polynomial.X ^ a i - Polynomial.X ^ a j : Polynomial k) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : Set.Infinite ((Set.univ : Set k) \ {0}) :=
        Set.infinite_univ.diff (Set.finite_singleton 0)
      refine hinf.mono ?_
      intro x hx
      have hx0 : x ≠ 0 := fun e => hx.2 e
      simp [Polynomial.IsRoot, hroot x hx0]
    have := congrArg (fun p : Polynomial k => p.coeff (a i)) hp
    simp [Polynomial.coeff_X_pow, hij] at this
  · intro hall t ht v ξ hsum
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have e : ∀ l, (t ^ a l * v l) * ξ l = t ^ a ⟨0, hn⟩ * (v l * ξ l) := by
        intro l
        rw [hall l ⟨0, hn⟩]; ring
      simp only [e]
      rw [← Finset.mul_sum, hsum, mul_zero]
