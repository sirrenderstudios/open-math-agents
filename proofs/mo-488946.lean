-- Upstream: statements/mo-488946.lean (declaration OMA.S_mo_488946.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_488946
import Mathlib

open OMA.S_mo_488946

theorem OMA.solution : type_of% @OMA.S_mo_488946.main := by
  intro N _ x hx φ hφ
  set H := Subgroup.closure
    ({SemidirectProduct.inl (x 0),
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))} : Set (N ⋊[φ] Multiplicative ℤ)) with hH
  have ht : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : N ⋊[φ] Multiplicative ℤ) ∈ H :=
    Subgroup.subset_closure (by simp)
  have h0 : (SemidirectProduct.inl (x 0) : N ⋊[φ] Multiplicative ℤ) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hx' : ∀ n : ℤ, (SemidirectProduct.inl (x n) : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro n
    induction n using Int.induction_on with
    | zero => exact h0
    | succ i ih =>
      rw [← hφ, SemidirectProduct.inl_aut, map_inv]
      exact H.mul_mem (H.mul_mem ht ih) (H.inv_mem ht)
    | pred i ih =>
      have e := hφ (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at e
      have E : (SemidirectProduct.inl (x (-(i : ℤ))) : N ⋊[φ] Multiplicative ℤ) =
          SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
            SemidirectProduct.inl (x (-(i : ℤ) - 1)) *
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ := by
        rw [← e, SemidirectProduct.inl_aut, map_inv]
      have E2 : (SemidirectProduct.inl (x (-(i : ℤ) - 1)) : N ⋊[φ] Multiplicative ℤ) =
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
            SemidirectProduct.inl (x (-(i : ℤ))) *
            SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
        rw [E]; group
      rw [E2]
      exact H.mul_mem (H.mul_mem (H.inv_mem ht) ih) ht
  have hN : ∀ n : N, (SemidirectProduct.inl n : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro n
    have hn : n ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top n
    exact (Subgroup.closure_le (H.comap (SemidirectProduct.inl : N →* N ⋊[φ] Multiplicative ℤ))).2
      (by rintro _ ⟨k, rfl⟩; exact hx' k) hn
  have hr : ∀ g : Multiplicative ℤ, (SemidirectProduct.inr g : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro g
    have hg : g = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) := by
      rw [← ofAdd_zsmul]; simp
    rw [hg, map_zpow]
    exact Subgroup.zpow_mem _ ht _
  refine eq_top_iff.2 fun p _ => ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right p]
  exact H.mul_mem (hN _) (hr _)
