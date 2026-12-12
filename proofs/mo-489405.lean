-- Upstream: statements/mo-489405.lean (declaration OMA.S_mo_489405.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489405
import Mathlib

open OMA.S_mo_489405

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := by
  intro P _
  unfold IsCountablyClosed IsCountablyDirectedClosed
  constructor
  · intro h D hne hc hdir
    have step : ∀ x : D, ∀ d : D, ∃ z : D, z.1 ≤ x.1 ∧ z.1 ≤ d.1 := by
      intro x d
      obtain ⟨z, hz, h1, h2⟩ := hdir x.1 x.2 d.1 d.2
      exact ⟨⟨z, hz⟩, h1, h2⟩
    choose s hs1 hs2 using step
    obtain ⟨d0, hd0⟩ := hne
    obtain ⟨e, he⟩ : ∃ e : ℕ → D, Function.Surjective e := by
      haveI : Nonempty D := ⟨⟨d0, hd0⟩⟩
      haveI : Countable D := hc.to_subtype
      exact exists_surjective_nat D
    let g : ℕ → D := fun n => Nat.rec (motive := fun _ => D) (e 0) (fun k gk => s gk (e (k + 1))) n
    have hg : Antitone (fun n => (g n).1) := by
      refine antitone_nat_of_succ_le ?_
      intro n
      exact hs1 (g n) (e (n + 1))
    obtain ⟨q, hq⟩ := h _ hg
    refine ⟨q, fun d hd => ?_⟩
    obtain ⟨n, hn⟩ := he ⟨d, hd⟩
    have hd' : d = (e n).1 := by rw [hn]
    rw [hd']
    cases n with
    | zero => exact hq 0
    | succ k => exact (hq (k + 1)).trans (hs2 (g k) (e (k + 1)))
  · intro h f hf
    obtain ⟨q, hq⟩ := h (Set.range f) (Set.range_nonempty f) (Set.countable_range f) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨f (max i j), ⟨_, rfl⟩, hf (le_max_left i j), hf (le_max_right i j)⟩)
    exact ⟨q, fun n => hq _ ⟨n, rfl⟩⟩
