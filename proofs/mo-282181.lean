import OMAStatements.S_mo_282181

/-!
Proof. The first three conjuncts are the Kleisli monad laws for the multiset monad:
`Multiset.singleton_bind`, `Multiset.bind_singleton` (with `map_id`) and `Multiset.bind_assoc`.

For the last conjunct, suppose a natural counit `ε` existed. Apply naturality to the empty
multiset on `Bool` with `f = not`: since `map not 0 = 0`, we get `ε Bool 0 = not (ε Bool 0)`,
which is impossible. So the multiset endofunctor admits no natural counit, even on nonempty types.
-/

open OMA.S_mo_282181 in
theorem OMA.solution : type_of% @OMA.S_mo_282181.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V W v f
    simp [subst, atom]
  · intro V s
    show (s.bind fun x => ({id x} : Multiset V)) = s
    rw [Multiset.bind_singleton, Multiset.map_id]
  · intro V W U s f g
    simp only [subst]
    exact Multiset.bind_assoc
  · rintro ⟨ε, hε⟩
    have h := hε Bool Bool not 0
    rw [Multiset.map_zero] at h
    cases hb : ε Bool 0 <;> rw [hb] at h <;> simp at h
