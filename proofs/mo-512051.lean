import OMAStatements.S_mo_512051

/-!
Let `G = (ZMod n)ˣ` and `phi : ℤ^N → G`, `e ↦ ∏ i, r i ^ e i`. It is a surjective group
homomorphism, so its kernel `K` has index `|G| = totient n`. The rows of `M` lie in `K`, so the
lattice `L` spanned by the rows satisfies `L ≤ K`, hence `K.index ∣ L.index`. Since `det M ≠ 0`
the rows are linearly independent and form a basis of `L`, so `L.index = |det M|`
(`AddSubgroup.index_eq_natAbs_det`). Therefore `totient n ∣ det M`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_512051.main := by
  intro n N _ r M hgen hrel hdet
  let φ : (Fin N → ℤ) →+ Additive (ZMod n)ˣ :=
    { toFun := fun e => Additive.ofMul (∏ i, r i ^ e i)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul] }
  have hsurj : Function.Surjective φ := fun g => by
    obtain ⟨e, he⟩ := hgen (Additive.toMul g)
    refine ⟨e, ?_⟩
    change Additive.ofMul (∏ i, r i ^ e i) = g
    rw [he]; rfl
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let bN := Module.Basis.span hli
  let L : AddSubgroup (Fin N → ℤ) := (Submodule.span ℤ (Set.range fun i => M i)).toAddSubgroup
  have hidx : L.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin N)) L bN]
    congr 1
    rw [Pi.basisFun_det]
    have e : (fun x => ((Module.Basis.span hli x : _) : Fin N → ℤ)) = fun i => M i :=
      funext (Module.Basis.coe_span_apply hli)
    simp only [bN]
    rw [e]
    rfl
  have hle : L ≤ φ.ker := by
    intro x hx
    have hS : Submodule.span ℤ (Set.range fun i => M i) ≤ φ.ker.toIntSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change Additive.ofMul (∏ i, r i ^ M j i) = 0
      rw [hrel j]; rfl
    exact hS hx
  have hK : φ.ker.index = n.totient := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
    rw [← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    rfl
  have hd := AddSubgroup.index_dvd_of_le hle
  rw [hK, hidx] at hd
  exact Int.natCast_dvd.mpr hd
