-- Upstream: statements/mo-371724.lean (declaration OMA.S_mo_371724.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_371724
import Mathlib

open OMA.S_mo_371724 in
theorem OMA.solution : type_of% @OMA.S_mo_371724.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ B _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, p⟩ ⟨b, q⟩ ⟨c, r⟩
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨mul_assoc _ _ _, ?_⟩
      ext x
      simp [dualLeftAct, dualRightAct, mul_assoc]
      abel
    · rintro ⟨a, q⟩
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨⟨one_mul _, ?_⟩, ⟨mul_one _, ?_⟩⟩ <;> ext x <;> simp [dualLeftAct, dualRightAct]
    · intro q q'
      simp only [trivExtMul, TrivExt.mk.injEq]
      refine ⟨zero_mul _, ?_⟩
      ext x
      simp [dualLeftAct, dualRightAct]
  · intro K _ B _ _
    refine ⟨?_, ?_⟩
    · rintro ⟨a, p⟩ ⟨b, q⟩
      simp [trivExtTrace, trivExtMul, dualLeftAct, dualRightAct]
      abel
    · rintro ⟨a, q⟩ h
      have h1 := fun b : B => h ⟨b, 0⟩
      have h2 := fun p : Module.Dual K B => h ⟨0, p⟩
      simp [trivExtTrace, trivExtMul, dualLeftAct, dualRightAct] at h1 h2
      simp only [TrivExt.mk.injEq]
      exact ⟨(Module.forall_dual_apply_eq_zero_iff K a).mp h2, LinearMap.ext h1⟩
  · intro K _
    refine ⟨fun x => ⟨x.a0, x.a1 • (LinearMap.id : Module.Dual K K)⟩,
      fun y => ⟨y.fst, y.snd 1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩
      simp
    · rintro ⟨a, q⟩
      simp only [TrivExt.mk.injEq, true_and]
      ext
      simp
    · rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [dualNumMul, trivExtMul, TrivExt.mk.injEq, true_and]
      ext
      simp [dualLeftAct, dualRightAct]
      ring
    · rintro c ⟨a, b⟩
      simp only [TrivExt.mk.injEq, true_and]
      rw [smul_smul]
    · rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [TrivExt.mk.injEq, true_and]
      rw [add_smul]
  · intro K _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
      simp only [truncPoly3Mul]
      ring
    · rintro ⟨a, b, c⟩ h
      have e0 := h ⟨0, 0, 1⟩
      have e1 := h ⟨0, 1, 0⟩
      have e2 := h ⟨1, 0, 0⟩
      simp [truncPoly3Mul] at e0 e1 e2
      simp [e0, e1, e2]
    · intro B _ _ f g ⟨hgf, hfg, hadd, hsmul⟩
      let L : (Fin 3 → K) →ₗ[K] B × Module.Dual K B :=
        { toFun := fun x => ((f ⟨x 0, x 1, x 2⟩).fst, (f ⟨x 0, x 1, x 2⟩).snd)
          map_add' := fun x y => by
            have := hadd ⟨x 0, x 1, x 2⟩ ⟨y 0, y 1, y 2⟩
            simp only [Pi.add_apply]
            rw [this]
            rfl
          map_smul' := fun c x => by
            have := hsmul c ⟨x 0, x 1, x 2⟩
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [this]
            rfl }
      have hb : Function.Bijective L := by
        constructor
        · intro x y hxy
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hxy
          have e : f ⟨x 0, x 1, x 2⟩ = f ⟨y 0, y 1, y 2⟩ := by
            rcases h1 : f ⟨x 0, x 1, x 2⟩ with ⟨p, q⟩
            rcases h2 : f ⟨y 0, y 1, y 2⟩ with ⟨p', q'⟩
            rw [h1, h2] at hxy
            simp only [TrivExt.mk.injEq]
            exact hxy
          have e2 := congrArg g e
          rw [hgf, hgf] at e2
          simp only [TruncPoly3.mk.injEq] at e2
          funext i
          fin_cases i
          · exact e2.1
          · exact e2.2.1
          · exact e2.2.2
        · rintro ⟨p, q⟩
          refine ⟨![(g ⟨p, q⟩).a0, (g ⟨p, q⟩).a1, (g ⟨p, q⟩).a2], ?_⟩
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          have : (⟨(g ⟨p, q⟩).a0, (g ⟨p, q⟩).a1, (g ⟨p, q⟩).a2⟩ : TruncPoly3 K) = g ⟨p, q⟩ := rfl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [this, hfg]
      let E := LinearEquiv.ofBijective L hb
      have : Module.Finite K (B × Module.Dual K B) := Module.Finite.equiv E
      have : Module.Finite K B :=
        Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B)) Prod.fst_surjective
      have h3 := E.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_prod, Subspace.dual_finrank_eq] at h3
      omega
  · intro r C v
    have hc : ∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j =
        ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j =
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
          ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j := by
      calc _ = (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
            ∑ i : Fin r, ∑ j : Fin r, v i * C j i * v j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hc]
    have ev : Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) := ⟨_, hs⟩
    refine ⟨ev, fun h3 => ?_⟩
    rw [h3] at ev
    exact absurd ev (by decide)
