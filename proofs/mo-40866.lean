import OMAStatements.S_mo_40866

theorem OMA.solution : type_of% @OMA.S_mo_40866.main := by
  let S := {l : List (Fin 2) | (1 : Fin 2) ∈ l}
  have hinf : S.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => List.replicate n (0 : Fin 2) ++ [1]) ?_ ?_
    · intro a b h
      have := congrArg List.length h
      simpa using this
    · intro n
      simp [S]
  have : Infinite S := hinf.to_subtype
  let _ : Encodable S := Encodable.ofCountable S
  let _ : Denumerable S := Denumerable.ofEncodableOfInfinite S
  let e : S ≃ ℤ := (Denumerable.eqv S).trans Equiv.intEquivNat.symm
  let τ : Multiplicative ℤ →* Equiv.Perm S :=
    (e.symm.permCongrHom.toMonoidHom).comp (zpowersHom _ (Equiv.addRight (1 : ℤ)))
  refine ⟨Equiv.Perm.ofSubtype.comp τ, [1], ?_⟩
  have h1 : ([1] : List (Fin 2)) ∈ S := by simp [S]
  have key : ∀ g : Multiplicative ℤ,
      (Equiv.Perm.ofSubtype.comp τ) g [1] = (τ g ⟨[1], h1⟩ : List (Fin 2)) := by
    intro g
    exact Equiv.Perm.ofSubtype_apply_of_mem _ h1
  have hτ : ∀ (g : Multiplicative ℤ) (x : S), τ g x = e.symm (e x + Multiplicative.toAdd g) := by
    intro g x
    simp [τ, Equiv.permCongr_apply]
  have trans : ∀ y : S, ∃ g : Multiplicative ℤ, τ g ⟨[1], h1⟩ = y := by
    intro y
    refine ⟨Multiplicative.ofAdd (e y - e ⟨[1], h1⟩), ?_⟩
    rw [hτ]
    simp
  have desc : ∀ u : List (Fin 2), (1 : Fin 2) ∈ u → List.Lex (· < ·) (0 :: u) u := by
    intro u
    induction u with
    | nil => simp
    | cons a t ih =>
      intro hu
      fin_cases a
      · have ht : (1 : Fin 2) ∈ t := by simpa using hu
        exact List.Lex.cons (ih ht)
      · exact List.Lex.rel (by decide)
  rintro ⟨u, ⟨g, rfl⟩, hmin⟩
  rw [key] at hmin
  generalize τ g ⟨[1], h1⟩ = y at hmin
  obtain ⟨x, hx⟩ := y
  have hS : (0 :: x) ∈ S := List.mem_cons_of_mem _ hx
  obtain ⟨g', hg'⟩ := trans ⟨0 :: x, hS⟩
  have hlt := hmin (0 :: x) ⟨g', by rw [key, hg']⟩ (by
    intro h
    have := congrArg List.length h
    simp at this)
  exact asymm hlt (desc x hx)
