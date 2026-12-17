-- Upstream: statements/mo-264208.lean (declaration OMA.S_mo_264208.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_264208
import Mathlib

open OMA.S_mo_264208

theorem OMA.solution : type_of% @OMA.S_mo_264208.main := by
  intro T G _ _ M
  have part1 : ∀ (k : ℤ) (g : G k), M.fibre k g = alpha → k = 0 := by
    intro k g h
    have := M.commutator k g 0
    rw [h] at this
    simpa [alpha] using this
  refine ⟨part1, ?_⟩
  let φ : G 0 → T → Vec := fun g x => M.normalize (M.velocity 0 g x)
  have hφ : Continuous φ := M.transport
  have hfib : ∀ g : G 0, M.fibre 0 g = alpha ↔ ∀ i, M.H g i 0 = alpha i := by
    intro g
    constructor
    · intro h i; rw [← M.column, h]
    · intro h; funext i; rw [M.column, h]
  have hid : M.fibre 0 M.identity = alpha := (hfib _).mpr M.idColumn
  have sub : ∀ g : G 0, M.fibre 0 g = alpha → φ '' {h | M.H h = M.H g} ⊆ fields M := by
    rintro g hg _ ⟨h, hh, rfl⟩
    refine ⟨0, h, ?_, rfl⟩
    rw [hfib] at hg ⊢
    intro i
    rw [show M.H h = M.H g from hh]
    exact hg i
  have key : ∀ g : G 0, M.fibre 0 g = alpha → JoinedIn (fields M) (φ g) (φ M.identity) := by
    intro g hg
    obtain ⟨l, hl, hv⟩ := M.linearize g
    obtain ⟨l', hl', hv'⟩ := M.linearize M.identity
    have e : φ l = φ l' := by
      funext x
      simp only [φ]
      congr 1
      funext i
      rw [hv, hv', M.idColumn, (hfib g).mp hg i]
    have j1 := (hl.map hφ).mono (sub g hg)
    have j2 := (hl'.map hφ).mono (sub _ hid)
    rw [e] at j1
    exact j1.symm.trans j2
  refine ⟨φ M.identity, ⟨0, M.identity, hid, rfl⟩, ?_⟩
  rintro f ⟨k, g, hg, rfl⟩
  obtain rfl := part1 k g hg
  exact (key g hg).symm
