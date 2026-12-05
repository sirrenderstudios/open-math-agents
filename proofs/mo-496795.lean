import OMAStatements.S_mo_496795

/-!
Proof. Let `Y = ihom (Λ[n, k]) X`. An `m`-simplex `x` of `Y` corresponds (Yoneda, then
uncurrying) to a family of horns `uncurry (yonedaEquiv.symm x) : Λ[n, k] ⊗ Δ[m] ⟶ X`.
Define `F` at `m` to be the set of those `x` whose family extends along `Λ[n, k].ι ▷ Δ[m]`
to `Δ[n] ⊗ Δ[m]`.

This is closed under simplicial operators: for `g : m' ⟶ m` the restricted family is
`Λ[n, k] ◁ Δ(g) ≫ uncurry (yonedaEquiv.symm x)` (Yoneda naturality and `uncurry_natural_left`),
and if `f` extends the original family then `Δ[n] ◁ Δ(g) ≫ f` extends the restricted one by
the interchange law `whisker_exchange`.

The membership criterion for `yonedaEquiv (curry h)` holds since `yonedaEquiv.symm` and
`uncurry` undo `yonedaEquiv` and `curry`.
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed in
theorem OMA.solution : type_of% @OMA.S_mo_496795.main := by
  intro X n k
  refine ⟨⟨fun U => {x | ∃ f : Δ[n] ⊗ SSet.stdSimplex.obj U.unop ⟶ X,
      (SSet.horn n k).ι ▷ SSet.stdSimplex.obj U.unop ≫ f = uncurry (SSet.yonedaEquiv.symm x)},
    ?_⟩, ?_⟩
  · intro U V i x hx
    obtain ⟨f, hf⟩ := hx
    refine ⟨Δ[n] ◁ SSet.stdSimplex.map i.unop ≫ f, ?_⟩
    have e : SSet.yonedaEquiv.symm (((ihom (SSet.horn n k).toSSet).obj X).map i x) =
        SSet.stdSimplex.map i.unop ≫ SSet.yonedaEquiv.symm x := by
      rw [SSet.yonedaEquiv_symm_naturality_left]
      rfl
    rw [e, uncurry_natural_left, ← hf, ← Category.assoc, ← Category.assoc,
      whisker_exchange]
  · intro m h
    simp only [Set.mem_ofPred_eq, Opposite.unop_op, Equiv.symm_apply_apply, uncurry_curry]
