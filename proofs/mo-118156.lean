-- Upstream: statements/mo-118156.lean (declaration OMA.S_mo_118156.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_118156
import Mathlib

open OMA.S_mo_118156

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  have key : ∀ n : ℕ, ∀ a b c d : ℤ, a.natAbs + b.natAbs + c.natAbs + d.natAbs = n →
      a ^ 2 - a * b + b ^ 2 = 2 * (c ^ 2 - c * d + d ^ 2) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b c d hn h
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' a <;> obtain ⟨l, hl | hl⟩ := Int.even_or_odd' b
      · subst hk hl
        have h' : c ^ 2 - c * d + d ^ 2 = 2 * (k ^ 2 - k * l + l ^ 2) := by linarith
        by_cases hkl : k = 0 ∧ l = 0
        · obtain ⟨rfl, rfl⟩ := hkl
          have hc : c = 0 := by nlinarith [sq_nonneg (c - d), sq_nonneg c, sq_nonneg d]
          have hd : d = 0 := by nlinarith [sq_nonneg (c - d), sq_nonneg c, sq_nonneg d]
          simp [hc, hd]
        · have hlt : c.natAbs + d.natAbs + k.natAbs + l.natAbs < n := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih _ hlt c d k l rfl h'
          exact ⟨by omega, by omega, h1, h2⟩
      all_goals (exfalso; subst hk hl; ring_nf at h; omega)
  intro a b c d h
  exact key _ a b c d rfl h
