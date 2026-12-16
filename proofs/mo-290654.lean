-- Upstream: statements/mo-290654.lean (declaration OMA.S_mo_290654.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_290654
import Mathlib

open OMA.S_mo_290654

namespace OMA.Aux_mo_290654

theorem ratPow_eq (x : ℚ) (n : ℕ) : ratPow x n = x ^ n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih => simp [ratPow, ih, pow_succ]

theorem ratSum_eq (l : List ℚ) : ratSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratSum, ih]

theorem ratProd_eq (l : List ℚ) : ratProd l = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ratProd, ih]

theorem frobGenus_eq (w : List ℚ) (g : ℕ) :
    frobGenus w g = (w.map fun θ => θ * θ⁻¹ ^ g).sum := by
  simp [frobGenus, ratSum_eq, ratPow_eq]

theorem frobSurface_eq (w : List ℚ) (M : List ℕ) :
    frobSurface w M = (M.map (frobGenus w)).prod := by
  simp [frobSurface, ratProd_eq]

theorem two_inj : Function.Injective fun g : ℕ => -(2 * (2 : ℚ)⁻¹ ^ g) := by
  intro a b h
  simp only [neg_inj, mul_eq_mul_left_iff, two_ne_zero, or_false] at h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h

end OMA.Aux_mo_290654

open OMA.Aux_mo_290654 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  refine ⟨⟨2, by norm_num, fun g₁ g₂ h => ?_⟩, fun θ hθ => ?_, ?_⟩
  · simp only [frobGenus_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h
    exact two_inj (by simp only [h])
  · simp only [frobSurface_eq, frobGenus_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one]
    field_simp
  · intro M₁ M₂ h g
    let c : ℕ → ℚ := fun g => -(2 * (2 : ℚ)⁻¹ ^ g)
    have hgen : ∀ (m : ℕ) (g : ℕ),
        frobGenus (2 :: List.replicate m 1) g = (m : ℚ) - c g := by
      intro m g
      simp [frobGenus_eq, c, List.map_replicate, List.sum_replicate]
      ring
    have hsurf : ∀ (m : ℕ) (M : List ℕ),
        frobSurface (2 :: List.replicate m 1) M = (M.map fun g => (m : ℚ) - c g).prod := by
      intro m M
      rw [frobSurface_eq]
      congr 1
      exact List.map_congr_left (fun g _ => hgen m g)
    have hm : ∀ m : ℕ, (M₁.map fun g => (m : ℚ) - c g).prod =
        (M₂.map fun g => (m : ℚ) - c g).prod := by
      intro m
      rw [← hsurf, ← hsurf]
      apply h
      intro θ hθ
      simp only [List.mem_cons, List.mem_replicate] at hθ
      rcases hθ with rfl | ⟨_, rfl⟩ <;> norm_num
    let P : List ℕ → ℚ[X] := fun M =>
      (((M : Multiset ℕ).map c).map fun a => X - C a).prod
    have heval : ∀ (M : List ℕ) (x : ℚ), (P M).eval x = (M.map fun g => x - c g).prod := by
      intro M x
      simp [P, Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_list_prod,
        List.map_map, Function.comp_def]
    have hP : P M₁ = P M₂ := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℚ)) Nat.cast_injective
      intro m
      show (P M₁).eval (m : ℚ) = (P M₂).eval (m : ℚ)
      rw [heval, heval]
      exact hm m
    have hroots : ((M₁ : Multiset ℕ).map c) = ((M₂ : Multiset ℕ).map c) := by
      have hr : ∀ M : List ℕ, (P M).roots = (M : Multiset ℕ).map c :=
        fun M => Polynomial.roots_multiset_prod_X_sub_C _
      rw [← hr M₁, ← hr M₂, hP]
    have hM := Multiset.map_injective two_inj hroots
    have := congrArg (Multiset.count g) hM
    simpa using this
