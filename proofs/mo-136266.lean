import OMAStatements.S_mo_136266
import Mathlib

open OMA.S_mo_136266

theorem OMA.solution : type_of% @OMA.S_mo_136266.main := by
  refine ⟨fun K V _ _ _ => inferInstance, ?_⟩
  intro K _
  refine ⟨fun f => ⟨f⁻¹, by ext n; by_cases h : f n = 0 <;> simp [h]⟩, ?_⟩
  rintro ⟨s, hs⟩
  set u := s (Submodule.mkQ (finSuppIdeal K) 1) with hudef
  have hu : ∀ n, u n = 0 := by
    intro n
    let e : ℕ → K := Pi.single n 1
    have he : e ∈ finSuppIdeal K := by
      show (Function.support e).Finite
      exact (Set.finite_singleton n).subset Pi.support_single_subset
    have h1 : e • (Submodule.mkQ (finSuppIdeal K) 1) = 0 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero _).2 he
    have h2 : e • u = 0 := by
      rw [hudef, ← LinearMap.map_smul, h1, LinearMap.map_zero]
    have := congrFun h2 n
    simpa [e] using this
  have hu0 : u = 0 := funext hu
  have h3 : Submodule.mkQ (finSuppIdeal K) 1 = 0 := by
    have := LinearMap.congr_fun hs (Submodule.mkQ (finSuppIdeal K) 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← this, ← hudef, hu0, LinearMap.map_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
  have hfin : (Function.support (1 : ℕ → K)).Finite := h3
  rw [Function.support_one] at hfin
  exact Set.infinite_univ hfin
