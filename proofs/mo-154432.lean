-- Upstream: statements/mo-154432.lean (declaration OMA.S_mo_154432.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_154432
import Mathlib

open OMA.S_mo_154432

theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  classical
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨SimpleGraph.Coloring.mk (fun p => (hA p).choose) ?_⟩
    intro p q hpq heq
    obtain ⟨j, hp, hq, hne⟩ := hpq
    have h1 := (hA p).choose_spec ⟨j, hp⟩
    have h2 := (hA q).choose_spec ⟨j, hq⟩
    rw [heq] at h1
    exact hne (h1.symm.trans h2)
  · rintro ⟨c⟩
    let A : Fin n → Fin k → Fin v := fun i j =>
      if h : ∃ q : Interaction k v t, c q = i ∧ j ∈ q.cols then
        h.choose.symbol ⟨j, h.choose_spec.2⟩
      else ⟨0, hv⟩
    refine ⟨A, ?_⟩
    intro p
    refine ⟨c p, ?_⟩
    rintro ⟨j, hj⟩
    have h : ∃ q : Interaction k v t, c q = c p ∧ j ∈ q.cols := ⟨p, rfl, hj⟩
    show (if h : ∃ q : Interaction k v t, c q = c p ∧ j ∈ q.cols then
        h.choose.symbol ⟨j, h.choose_spec.2⟩ else ⟨0, hv⟩) = p.symbol ⟨j, hj⟩
    rw [dif_pos h]
    by_contra hne
    have hadj : (conflictGraph k v t).Adj h.choose p := ⟨j, h.choose_spec.2, hj, hne⟩
    exact c.valid hadj h.choose_spec.1
