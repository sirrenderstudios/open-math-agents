import OMAStatements.S_mo_160530

open OMA.S_mo_160530

private def H4 : Fin 4 → Fin 4 → Bool :=
  ![ ![true, true, true, true],
     ![true, true, false, false],
     ![true, false, true, false],
     ![true, false, false, true] ]

private lemma H4_mem : Ortho H4 ∧ ¬ ∃ r : Fin 4 → Bool, ∀ i, dot r (H4 i) = 0 := by
  unfold Ortho
  decide +kernel

private lemma ext1 : ∀ a : Fin 4 → Bool, ∃ r : Fin 4 → Bool, dot r a = 0 := by
  decide +kernel

private lemma ext2 : ∀ a b : Fin 4 → Bool, dot a b = 0 →
    ∃ r : Fin 4 → Bool, dot r a = 0 ∧ dot r b = 0 := by
  decide +kernel

private lemma ext3 : ∀ a b c : Fin 4 → Bool,
    dot a b = 0 → dot a c = 0 → dot b c = 0 →
    let r : Fin 4 → Bool := fun k => (a k == b k) == c k
    dot r a = 0 ∧ dot r b = 0 ∧ dot r c = 0 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  refine ⟨⟨H4, H4_mem⟩, ?_⟩
  intro m hm
  rcases hm with ⟨M, hO, hno⟩
  by_contra hlt
  push Not at hlt
  interval_cases m
  · exact hno ⟨fun _ => true, fun i => i.elim0⟩
  · rcases ext1 (M 0) with ⟨r, hr⟩
    exact hno ⟨r, fun i => by fin_cases i; exact hr⟩
  · have h01 : dot (M 0) (M 1) = 0 := hO 0 1 (by decide)
    rcases ext2 (M 0) (M 1) h01 with ⟨r, hr0, hr1⟩
    exact hno ⟨r, fun i => by fin_cases i; exact hr0; exact hr1⟩
  · have h01 : dot (M 0) (M 1) = 0 := hO 0 1 (by decide)
    have h02 : dot (M 0) (M 2) = 0 := hO 0 2 (by decide)
    have h12 : dot (M 1) (M 2) = 0 := hO 1 2 (by decide)
    have h := ext3 (M 0) (M 1) (M 2) h01 h02 h12
    refine hno ⟨fun k => (M 0 k == M 1 k) == M 2 k, fun i => ?_⟩
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
