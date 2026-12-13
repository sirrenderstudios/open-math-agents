import OMAStatements.S_mo_309597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309597.main := by
  intro m k _ hk c a hrec
  have hex : ∃ x y : ℕ, x < y ∧
      (fun i : Fin k => a (x + i.val)) = (fun i : Fin k => a (y + i.val)) := by
    obtain ⟨x, y, hxy, he⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => fun i : Fin k => a (n + i.val))
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, he⟩
    · exact ⟨y, x, h, he.symm⟩
  obtain ⟨x, y, hlt, he⟩ := hex
  have key : ∀ j : ℕ, a (x + j) = a (y + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < k
      · exact congrFun he ⟨j, hj⟩
      · have e1 : x + j = (x + (j - k)) + k := by omega
        have e2 : y + j = (y + (j - k)) + k := by omega
        rw [e1, e2, hrec, hrec]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := i.2
        have h3 := ih (j - k + i.val) (by omega)
        rw [show x + (j - k) + i.val = x + (j - k + i.val) by omega,
          show y + (j - k) + i.val = y + (j - k + i.val) by omega, h3]
  refine ⟨x, y - x, by omega, fun n hn => ?_⟩
  have h4 := key (n - x)
  rw [show x + (n - x) = n by omega, show y + (n - x) = n + (y - x) by omega] at h4
  exact h4.symm
