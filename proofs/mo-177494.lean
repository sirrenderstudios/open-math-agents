-- Upstream: statements/mo-177494.lean (declaration OMA.S_mo_177494.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_177494
import Mathlib

namespace OMA.P_mo_177494

theorem main_proof : type_of% @OMA.S_mo_177494.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro k hk
    exact ⟨((ZMod.chineseRemainder (Nat.coprime_two_left.mpr hk)).toAddEquiv).symm⟩
  · intro m hm
    haveI : NeZero (2 * m) := ⟨by omega⟩
    have hcard : Nat.card (ZMod 2 × ZMod (2 * m)) = 4 * m := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card, ZMod.card]
      ring
    have hkill : ∀ x : ZMod 2 × ZMod (2 * m), (2 * m) • x = 0 := by
      intro ⟨a, b⟩
      rw [Prod.smul_mk, Prod.mk_eq_zero]
      constructor
      · rw [nsmul_eq_mul]
        have h0 : ((2 * m : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨m, rfl⟩
        rw [h0, zero_mul]
      · rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    refine ⟨hcard, hkill, ?_⟩
    rintro ⟨g, hg⟩
    have hsurj : Function.Surjective (fun k : Fin (2 * m) => k.1 • g) := by
      intro x
      obtain ⟨r, rfl⟩ := hg x
      refine ⟨⟨r % (2 * m), Nat.mod_lt r (by omega)⟩, ?_⟩
      have hdiv : r = 2 * m * (r / (2 * m)) + r % (2 * m) := (Nat.div_add_mod r (2 * m)).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_nsmul, hkill _, smul_zero, zero_add]
    have hle := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin] at hle
    omega
  · refine ⟨?_, by omega, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_num
    · intro x
      funext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
      have h0 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h0, zero_mul]

end OMA.P_mo_177494

theorem OMA.solution : type_of% @OMA.S_mo_177494.main := OMA.P_mo_177494.main_proof
