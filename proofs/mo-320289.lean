import OMAStatements.S_mo_320289

/-!
Disproof of the proposed correspondence (the statement asserts its failure).

Every `Lift` is the identity map, and the straight homotopy `K (b, t) = b` shows that any two
lifts are related by `Vert`. So a correspondence would make every two pairs `IsoOver`. But
`p (b, x) = (b, (x, 0))` and `q (b, x) = (b, (x, 1))` are not: `q (f z)` always has last
coordinate `1`, while `p z` has last coordinate `0`.
-/

namespace OMA.S_mo_320289

theorem solution_aux : ¬ ∃ a : PairMap → Lift, ∀ p q, IsoOver p q ↔ Vert (a p) (a q) := by
  rintro ⟨a, ha⟩
  let p : PairMap := ⟨⟨fun z : E => ((z.1, (z.2, 0)) : F), by fun_prop⟩,
    fun _ _ => rfl, fun _ _ _ => by ext <;> simp⟩
  let q : PairMap := ⟨⟨fun z : E => ((z.1, (z.2, 1)) : F), by fun_prop⟩,
    fun _ _ => rfl, fun _ _ _ => by ext <;> simp⟩
  have hv : Vert (a p) (a q) :=
    ⟨⟨fun z => z.1, continuous_fst.comp continuous_id⟩, fun b => ((a p).2 b).symm,
      fun b => ((a q).2 b).symm, fun _ _ => rfl⟩
  obtain ⟨f, -, -, hf⟩ := (ha p q).2 hv
  have := congrArg (fun w : F => w.2.2) (hf (0, 0))
  simp [p, q] at this

end OMA.S_mo_320289

theorem OMA.solution : type_of% @OMA.S_mo_320289.main :=
  OMA.S_mo_320289.solution_aux
