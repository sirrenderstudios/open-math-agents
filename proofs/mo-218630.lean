-- Upstream: statements/mo-218630.lean (declaration OMA.S_mo_218630.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_218630
import Mathlib

open OMA.S_mo_218630

theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have h1 : ∀ x : Conf M k, permAct 1 x = x := fun x =>
    Subtype.ext (funext fun i => by simp [permAct])
  have h2 : ∀ (σ τ : Equiv.Perm (Fin k)) (x : Conf M k),
      permAct (σ * τ) x = permAct σ (permAct τ x) := fun σ τ x =>
    Subtype.ext (funext fun i => by simp [permAct, mul_inv_rev])
  have h3 : ∀ (σ : Equiv.Perm (Fin k)) (x : Conf M k), permAct σ x = x → σ = 1 := by
    intro σ x h
    have h' : ∀ i, x.1 (σ⁻¹ i) = x.1 i := fun i => congrFun (congrArg Subtype.val h) i
    have hs : σ⁻¹ = 1 := Equiv.ext fun i => x.2 (h' i)
    exact inv_eq_one.mp hs
  refine ⟨h1, h2, h3, fun x => ?_⟩
  have inj : Function.Injective (fun σ : Equiv.Perm (Fin k) => permAct σ x) := by
    intro σ τ h
    have h' : permAct σ x = permAct τ x := h
    have hx : permAct (τ⁻¹ * σ) x = x := by rw [h2, h', ← h2, inv_mul_cancel, h1]
    have hone := h3 _ _ hx
    exact (inv_mul_eq_one.mp hone).symm
  rw [Nat.card_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
