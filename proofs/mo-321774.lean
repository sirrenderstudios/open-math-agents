import OMAStatements.S_mo_321774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321774.main := by
  intro V _ _ G _ hcard hore
  have hcn : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v := by
    intro u v huv hadj
    by_contra hno
    have hinter : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter] at hw
      exact hno ⟨w, (G.mem_neighborFinset u w).1 hw.1, ((G.mem_neighborFinset v w).1 hw.2).symm⟩
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_erase]
      rcases Finset.mem_union.1 hw with h | h
      · have h' := (G.mem_neighborFinset u w).1 h
        exact ⟨fun e => by subst e; exact hadj h', fun e => by subst e; exact G.irrefl h',
          Finset.mem_univ _⟩
      · have h' := (G.mem_neighborFinset v w).1 h
        exact ⟨fun e => by subst e; exact G.irrefl h', fun e => by subst e; exact hadj h'.symm,
          Finset.mem_univ _⟩
    have h1 := Finset.card_le_card hsub
    have h3 := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [hinter, Finset.card_empty, add_zero] at h3
    rw [h3, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
    have h2 := hore u v huv hadj
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at h1
    omega
  refine ⟨hcn, ?_⟩
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, inferInstance⟩
  by_cases huv : u = v
  · rw [huv]
  by_cases hadj : G.Adj u v
  · exact hadj.reachable
  obtain ⟨w, h1, h2⟩ := hcn u v huv hadj
  exact h1.reachable.trans h2.reachable
