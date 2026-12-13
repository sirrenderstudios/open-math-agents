-- Upstream: statements/mo-285204.lean (declaration OMA.S_mo_285204.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_285204
import Mathlib

open OMA.S_mo_285204

theorem OMA.solution : type_of% @OMA.S_mo_285204.main := by
  refine ⟨fun X => ⟨(fun x => (x, x), fun _ => PUnit.unit), ⟨fun _ => rfl, fun _ => rfl⟩,
    fun q hq => Prod.ext (funext fun x => Prod.ext (hq.1 x) (hq.2 x)) (Subsingleton.elim _ _)⟩,
    ?_, ?_⟩
  · intro X H
    have hΔ : ∀ x, H.Δ x = (x, x) := fun x => Prod.ext (H.counit_left x) (H.counit_right x)
    refine ⟨hΔ, ?_⟩
    let g : CommGroup X :=
      { mul := H.m, one := H.e, inv := H.S, mul_assoc := H.mul_assoc, one_mul := H.one_mul,
        mul_one := H.mul_one, mul_comm := H.mul_comm,
        inv_mul_cancel := fun x => by
          have := H.antipode_left x
          rw [hΔ] at this
          exact this }
    exact ⟨g, fun _ _ => rfl, rfl, fun _ => rfl⟩
  · intro X _
    refine ⟨⟨fun x y => x * y, 1, fun x => (x, x), fun _ => PUnit.unit, fun x => x⁻¹,
      mul_assoc, mul_comm, one_mul, mul_one, fun _ => rfl, fun _ => rfl,
      inv_mul_cancel, mul_inv_cancel⟩, ⟨fun _ _ => rfl, rfl⟩, ?_⟩
    rintro ⟨m, e, Δ, ε, S, a1, a2, a3, a4, c1, c2, s1, s2⟩ ⟨hm, he⟩
    have hm' : m = fun x y => x * y := funext fun x => funext fun y => hm x y
    have he' : e = 1 := he
    subst hm' he'
    have hΔ : Δ = fun x => (x, x) := funext fun x => Prod.ext (c1 x) (c2 x)
    subst hΔ
    have hS : S = fun x => x⁻¹ := funext fun x => by
      have := s1 x
      dsimp only at this
      exact eq_inv_of_mul_eq_one_left this
    subst hS
    have hε : ε = fun _ => PUnit.unit := funext fun _ => rfl
    subst hε
    rfl
