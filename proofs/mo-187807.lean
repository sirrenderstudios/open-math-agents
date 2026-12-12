-- Upstream: statements/mo-187807.lean (declaration OMA.S_mo_187807.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_187807
import Mathlib

open OMA.S_mo_187807

theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have p1 : ∀ (α : Fin 3 → Bool) (k : Fin 3 → ℤ), (∃ i : Fin 3, α i = false) → (1 / 4 : ℝ) ≤ diracEigSq α k := by
    rintro α k ⟨i, hi⟩
    have hk : (0:ℝ) ≤ (k i : ℝ) * ((k i : ℝ) + 1) := by
      have : (0:ℤ) ≤ k i * (k i + 1) := by rcases le_or_gt 0 (k i) with h | h <;> nlinarith
      exact_mod_cast this
    have h1 : (1/4:ℝ) ≤ shiftedMom α k i ^ 2 := by
      simp only [shiftedMom, hi, Bool.false_eq_true, if_false]
      nlinarith
    unfold diracEigSq
    calc (1/4:ℝ) ≤ shiftedMom α k i ^ 2 := h1
      _ ≤ ∑ j : Fin 3, shiftedMom α k j ^ 2 := Finset.single_le_sum (f := fun j => shiftedMom α k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have p2 : ∀ k : Fin 3 → ℤ, diracEigSq (fun _ => true) k = 0 ↔ k = 0 := by
    intro k
    have e : diracEigSq (fun _ => true) k = (k 0 : ℝ)^2 + (k 1 : ℝ)^2 + (k 2 : ℝ)^2 := by
      simp [diracEigSq, shiftedMom, Fin.sum_univ_three]
    rw [e]
    constructor
    · intro h
      have a0 : (k 0 : ℝ)^2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have a1 : (k 1 : ℝ)^2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have a2 : (k 2 : ℝ)^2 = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
      have b0 : k 0 = 0 := by exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp a0
      have b1 : k 1 = 0 := by exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp a1
      have b2 : k 2 = 0 := by exact_mod_cast (pow_eq_zero_iff two_ne_zero).mp a2
      funext i
      fin_cases i <;> simp [b0, b1, b2]
    · rintro rfl
      simp
  refine ⟨p1, p2, fun α => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩
    by_contra h
    obtain ⟨i, hi⟩ := not_forall.mp h
    have := p1 α k ⟨i, by simpa using hi⟩
    linarith
  · intro h
    have : α = fun _ => true := funext h
    subst this
    exact ⟨0, (p2 0).mpr rfl⟩
