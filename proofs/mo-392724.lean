import OMAStatements.S_mo_392724

/-!
Proof of the genus subquestion of mo-392724.

Part 1: shears compose additively, `shear x * shear y = shear (x + y)`, so the intertwining
condition at an arrow `e` says `g (t e) + a e = b e + g (s e)`, i.e. `a - b = cob (-g)`.
Hence two extensions are equivalent exactly when `a - b` lies in the range of the
coboundary map, i.e. when they agree in `HOne = coker cob`.

Part 2: by rank-nullity, `dim HOne + dim (range cob) = |E|` and
`dim (range cob) + dim (ker cob) = |V|`. The kernel of `cob` consists of the functions
constant along arrows, which is the image of the injective pullback map
`(Components → ℚ) → (V → ℚ)` along the quotient map, so `dim (ker cob) = #Components`.
-/

open OMA.S_mo_392724

theorem OMA.solution : type_of% @OMA.S_mo_392724.main := by
  intro V E _ _ s t
  constructor
  · intro a b
    rw [Submodule.Quotient.eq]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨-g, ?_⟩
      funext e
      have h := congrFun (congrFun (hg e) 0) 1
      simp [shear, Matrix.mul_apply, Fin.sum_univ_two] at h
      simp [cob]
      linarith
    · rintro ⟨g, hg⟩
      refine ⟨-g, fun e => ?_⟩
      have h := congrFun hg e
      simp [cob] at h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · classical
    have hq : Module.finrank ℚ (HOne s t) + Module.finrank ℚ (LinearMap.range (cob s t)) =
        Module.finrank ℚ (E → ℚ) := Submodule.finrank_quotient_add_finrank _
    letI : Fintype (Components s t) := Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
    have hr := LinearMap.finrank_range_add_finrank_ker (cob s t)
    let L : (Components s t → ℚ) →ₗ[ℚ] (V → ℚ) := LinearMap.funLeft ℚ ℚ (Quot.mk _)
    have hL : Function.Injective L :=
      LinearMap.funLeft_injective_of_surjective _ _ _ (Quot.mk_surjective)
    have hrange : LinearMap.range L = LinearMap.ker (cob s t) := by
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker]
        funext e
        have hc : (Quot.mk _ (s e) : Components s t) = Quot.mk _ (t e) :=
          Quot.sound ⟨e, rfl, rfl⟩
        simp [cob, L, LinearMap.funLeft_apply, hc]
      · intro f hf
        rw [LinearMap.mem_ker] at hf
        refine ⟨Quot.lift f ?_, ?_⟩
        · rintro x y ⟨e, rfl, rfl⟩
          have h := congrFun hf e
          simp [cob] at h
          linarith
        · funext v
          rfl
    have hk : Module.finrank ℚ (LinearMap.ker (cob s t)) = Nat.card (Components s t) := by
      rw [← hrange, LinearMap.finrank_range_of_inj hL, Module.finrank_fintype_fun_eq_card,
        Nat.card_eq_fintype_card]
    have hE : Module.finrank ℚ (E → ℚ) = Fintype.card E := Module.finrank_fintype_fun_eq_card ℚ
    have hV : Module.finrank ℚ (V → ℚ) = Fintype.card V := Module.finrank_fintype_fun_eq_card ℚ
    omega
