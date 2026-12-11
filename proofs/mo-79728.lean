-- Upstream: statements/mo-79728.lean (declaration OMA.S_mo_79728.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_79728
import Mathlib

namespace OMA.S_mo_79728

theorem sb_prod {R : Type} [CommRing R] : ∀ (n : ℕ) (x : Fin n → R), eulerPoly n x = ∏ i, x i
  | 0, _ => by simp [eulerPoly]
  | n + 1, x => by rw [eulerPoly, sb_prod n, Fin.prod_univ_succ]

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨fun h2 e he => ?_, fun h2 => ⟨1, one_ne_zero, ?_⟩⟩
    · have h : (2 : F) * e = 0 := by rw [two_mul]; nth_rewrite 1 [← he]; exact neg_add_cancel e
      exact (mul_eq_zero.mp h).resolve_left h2
    · have h : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
      exact neg_eq_of_add_eq_zero_left h
  · intro R _ n ε x
    simp only [sb_prod, Finset.prod_mul_distrib]
  · intro R _ n ε x
    simp only [sb_prod, Finset.prod_mul_distrib]
    exact ⟨fun h => by rw [h, one_mul], fun h => by rw [h, neg_one_mul]⟩
  · intro R _ n a b x
    have hs : swapFin a b x = fun i => x (Equiv.swap a b i) := by
      funext i
      simp only [swapFin, Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [hs, sb_prod, sb_prod]
    exact Equiv.prod_comp (Equiv.swap a b) x
  · intro R _ n x
    simp only [topPontryagin, sb_prod, Finset.prod_pow]
  · intro R _ n ε x hε
    simp only [topPontryagin, sb_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hε i with h | h <;> rw [h] <;> ring
  · intro F _ h2 n hn
    have hne : (1 : F) ≠ -1 := by
      intro h
      apply h2
      have h' : (1 : F) + 1 = 0 := by nth_rewrite 2 [h]; exact add_neg_cancel 1
      rw [← h', one_add_one_eq_two]
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨fun _ => 1, fun i => if i = i0 then -1 else 1, ?_, ?_, ?_⟩
    · simp only [topPontryagin, sb_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> ring
    · simp only [sb_prod, Finset.prod_ite_eq', Finset.mem_univ, if_true, Finset.prod_const_one]
    · simp only [sb_prod, Finset.prod_const_one]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_eq', if_pos (Finset.mem_univ _),
        Finset.prod_singleton]
      exact hne
  · intro H_M H_N gStar target e₁ e₂ hinj h1 h2
    exact hinj (h1.trans h2.symm)
  · intro H_M H_N _ _ gStar hadd hk e
    obtain ⟨k, hk0, hgk⟩ := hk
    refine ⟨e + k, ?_, ?_⟩
    · intro h
      apply hk0
      have := congrArg (fun z => z - e) h
      simpa using this
    · rw [hadd, hgk, add_zero]

end OMA.S_mo_79728

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := OMA.S_mo_79728.sb_main
