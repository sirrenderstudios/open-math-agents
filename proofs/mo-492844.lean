import OMAStatements.S_mo_492844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  constructor
  · intro M r hwf hext f hf x
    refine hwf.induction (C := fun y => f y = y) x (fun x ih => ?_)
    show f x = x
    apply hext
    intro z
    constructor
    · intro hz
      have h1 : r (f.symm z) x := by
        rw [← hf]; simpa using hz
      have h2 := ih _ h1
      rw [Equiv.apply_symm_apply] at h2
      rw [h2]; exact h1
    · intro hz
      have h3 := (hf z x).2 hz
      rwa [ih z hz] at h3
  · refine ⟨ℤ, (· < ·), ?_, ?_, Equiv.addRight 1, by simp, 0, by simp⟩
    · intro x y h
      rcases lt_trichotomy x y with h1 | h1 | h1
      · exact absurd ((h x).2 h1) (lt_irrefl x)
      · exact h1
      · exact absurd ((h y).1 h1) (lt_irrefl y)
    · intro h
      obtain ⟨m, -, hm⟩ := h.has_min Set.univ ⟨0, trivial⟩
      exact hm (m - 1) trivial (by omega)
