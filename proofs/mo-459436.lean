-- Upstream: statements/mo-459436.lean (declaration OMA.S_mo_459436.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_459436
import Mathlib

open OMA.S_mo_459436

theorem OMA.aux1 {R V1 V0 W1 W0 : Type*} [Ring R]
    [AddCommGroup V1] [Module R V1]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    [AddCommGroup W0] [Module R W0]
    (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
    (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
    (hcomm : f0.comp dX = dY.comp f1) :
    (fiberMap0 dY f0).comp (fiberMap1 dX f1) = 0 ∧
    (LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
      Function.Injective (hNeg1Map dX dY f1 f0 hcomm)) ∧
    (LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
      (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
    (LinearMap.range (fiberMap0 dY f0) = ⊤ ↔
      Function.Surjective (hZeroMap dX dY f1 f0 hcomm)) := by
  have hc : ∀ v, f0 (dX v) = dY (f1 v) := fun v => LinearMap.congr_fun hcomm v
  have ha : ∀ v, fiberMap1 dX f1 v = (dX v, f1 v) := fun _ => rfl
  have hb : ∀ p, fiberMap0 dY f0 p = f0 p.1 - dY p.2 := fun _ => rfl
  have hn : ∀ v, ((hNeg1Map dX dY f1 f0 hcomm v : LinearMap.ker dY) : W1) = f1 v.1 :=
    fun _ => rfl
  have hz : ∀ u, hZeroMap dX dY f1 f0 hcomm (Submodule.Quotient.mk u)
      = Submodule.Quotient.mk (f0 u) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun v => by simp [ha, hb, hc]
  · constructor
    · intro h
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : v.1 ∈ LinearMap.ker (fiberMap1 dX f1) := by
        rw [LinearMap.mem_ker, ha]
        exact Prod.ext (LinearMap.mem_ker.1 v.2) (congrArg Subtype.val hv)
      rw [h] at h1
      exact Subtype.ext ((Submodule.mem_bot R).1 h1)
    · intro h
      rw [LinearMap.ker_eq_bot']
      intro v hv
      rw [ha] at hv
      have h1 := Prod.ext_iff.1 hv
      have h2 := @h ⟨v, h1.1⟩ 0 (Subtype.ext (by rw [hn]; simpa using h1.2))
      exact congrArg Subtype.val h2
  · constructor
    · intro h
      refine ⟨fun w => ?_, ?_⟩
      · have h0 : ((0:V0), w.1) ∈ LinearMap.ker (fiberMap0 dY f0) := by
          rw [LinearMap.mem_ker, hb]; simp [LinearMap.mem_ker.1 w.2]
        rw [h] at h0
        obtain ⟨v, hv⟩ := h0
        rw [ha] at hv
        have h1 := Prod.ext_iff.1 hv
        exact ⟨⟨v, h1.1⟩, Subtype.ext h1.2⟩
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro q
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        intro hq
        rw [hz, Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨w, hw⟩ := hq
        have h0 : (u, w) ∈ LinearMap.ker (fiberMap0 dY f0) := by
          rw [LinearMap.mem_ker, hb]; simp [hw]
        rw [h] at h0
        obtain ⟨v, hv⟩ := h0
        rw [ha] at hv
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨v, (Prod.ext_iff.1 hv).1⟩
    · rintro ⟨hs, hi⟩
      apply le_antisymm
      · rintro ⟨u, w⟩ hp
        rw [LinearMap.mem_ker, hb] at hp
        have hp' : f0 u = dY w := sub_eq_zero.1 hp
        have hq : (Submodule.Quotient.mk u : V0 ⧸ LinearMap.range dX) = 0 :=
          hi (by rw [hz, map_zero, Submodule.Quotient.mk_eq_zero]; exact ⟨w, hp'.symm⟩)
        rw [Submodule.Quotient.mk_eq_zero] at hq
        obtain ⟨v, rfl⟩ := hq
        obtain ⟨v', hv'⟩ := hs ⟨w - f1 v, by
          rw [LinearMap.mem_ker, map_sub, ← hc, hp', sub_self]⟩
        have h2 : f1 v'.1 = w - f1 v := congrArg Subtype.val hv'
        refine ⟨v + v'.1, ?_⟩
        rw [ha]
        exact Prod.ext (by simp [LinearMap.mem_ker.1 v'.2]) (by simp [h2])
      · rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, ha, hb]; simp [hc]
  · constructor
    · intro h q
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hu : u ∈ LinearMap.range (fiberMap0 dY f0) := h ▸ Submodule.mem_top
      obtain ⟨⟨a, b⟩, hp⟩ := hu
      refine ⟨Submodule.Quotient.mk a, ?_⟩
      rw [hz, Submodule.Quotient.eq]
      exact ⟨b, by rw [← hp, hb]; simp⟩
    · intro h
      rw [eq_top_iff]
      intro u _
      obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk u)
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hz, Submodule.Quotient.eq] at hq
      obtain ⟨b, hb'⟩ := hq
      exact ⟨(a, b), by rw [hb]; simp [hb']⟩

theorem OMA.aux2.{u, v} {R : Type u} [Ring R] (S : Submodule R PUnit.{v+1}) (a b : PUnit.{v+1} ⧸ S) : a = b := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hcomm
    obtain ⟨k1, k2, k3, k4⟩ := OMA.aux1 dX dY f1 f0 hcomm
    refine ⟨k1, k2, k3, ?_, ?_⟩
    · constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨k2.1 a, (k3.1 b).1⟩, (k3.1 b).2⟩
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨k2.2 a, k3.2 ⟨b, c⟩⟩
    · constructor
      · rintro ⟨a, b, c⟩
        exact ⟨⟨k2.1 a, (k3.1 b).1⟩, (k3.1 b).2, k4.1 c⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        exact ⟨k2.2 a, k3.2 ⟨b, c⟩, k4.2 d⟩
  · intro R _ _ dX dY f1 f0 hcomm
    obtain ⟨k1, k2, k3, k4⟩ := OMA.aux1 dX dY f1 f0 hcomm
    have hns : ¬ Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro h
      obtain ⟨v, hv⟩ := h ⟨1, LinearMap.mem_ker.2 rfl⟩
      have h1 := congrArg Subtype.val hv
      change (0:R) = 1 at h1
      exact zero_ne_one h1
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun a b _ => OMA.aux2 _ _ _, hns,
      fun h => hns (k3.1 h).1⟩
  · intro R _ _ dX dY f1 f0 hcomm
    obtain ⟨k1, k2, k3, k4⟩ := OMA.aux1 dX dY f1 f0 hcomm
    have hni : ¬ Function.Injective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro h
      have h1 := @h ⟨1, LinearMap.mem_ker.2 rfl⟩ ⟨0, LinearMap.mem_ker.2 rfl⟩
        (Subsingleton.elim _ _)
      exact one_ne_zero (congrArg Subtype.val h1)
    exact ⟨fun b => ⟨0, Subsingleton.elim _ _⟩, fun a b _ => OMA.aux2 _ _ _, hni,
      fun h => hni (k2.1 h)⟩
  · intro R _ _ dX dY f1 f0 hcomm
    obtain ⟨k1, k2, k3, k4⟩ := OMA.aux1 dX dY f1 f0 hcomm
    have hni : ¬ Function.Injective (hZeroMap dX dY f1 f0 hcomm) := by
      intro h
      have h1 := @h (Submodule.Quotient.mk 1) (Submodule.Quotient.mk 0) (OMA.aux2 _ _ _)
      rw [Submodule.Quotient.eq] at h1
      obtain ⟨v, hv⟩ := h1
      change (0:R) = 1 - 0 at hv
      simp at hv
    exact ⟨⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩, hni,
      fun h => hni (k3.1 h).2⟩
