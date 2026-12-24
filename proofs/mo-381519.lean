-- Upstream: statements/mo-381519.lean (declaration OMA.S_mo_381519.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_381519
import Mathlib

namespace OMA.P_mo_381519

private lemma iteratedDeriv_const_mul_eq (ε : ℝ) (L : ℝ → ℝ) :
    ∀ n : ℕ, iteratedDeriv n (fun s => ε * L s) = fun s => ε * iteratedDeriv n L s
  | 0 => by ext s; simp
  | n + 1 => by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_const_mul_eq ε L n]
    exact deriv_const_mul_field ε

private lemma iteratedDeriv_sub_two_eq (L : ℝ → ℝ) :
    ∀ n : ℕ, iteratedDeriv n (fun s => L (2 - s)) = fun s => (-1 : ℝ) ^ n * iteratedDeriv n L (2 - s)
  | 0 => by ext s; simp
  | n + 1 => by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_sub_two_eq L n]
    rw [deriv_const_mul_field, deriv_comp_const_sub]
    ring

theorem main_proof : type_of% @OMA.S_mo_381519.main := by
  have part1 : ∀ (L : ℝ → ℝ) (ε : ℝ), (∀ s : ℝ, L (2 - s) = ε * L s) →
      (ε = -1 → ∀ m : ℕ, iteratedDeriv (2 * m) L 1 = 0) ∧
      (ε = 1 → ∀ m : ℕ, iteratedDeriv (2 * m + 1) L 1 = 0) := by
    intro L ε hL
    have hfun : (fun s => L (2 - s)) = fun s => ε * L s := funext hL
    have hkey : ∀ n : ℕ, (-1 : ℝ) ^ n * iteratedDeriv n L 1 = ε * iteratedDeriv n L 1 := by
      intro n
      have h1 := congr_fun (congr_arg (iteratedDeriv n) hfun) 1
      rw [iteratedDeriv_sub_two_eq, iteratedDeriv_const_mul_eq] at h1
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h1
    constructor
    · rintro rfl m
      have h := hkey (2 * m)
      have hp : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      rw [hp] at h
      linarith
    · rintro rfl m
      have h := hkey (2 * m + 1)
      have hp : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hp] at h
      linarith
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro L r hr
    constructor
    · intro hL
      have hL' : ∀ s : ℝ, L (2 - s) = (-1) * L s := fun s => by rw [hL s]; ring
      have heven : ∀ m, r ≠ 2 * m := by
        rintro m rfl
        exact hr ((part1 L (-1) hL').1 rfl m)
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | hodd
      · exact absurd (show r = 2 * m by omega) (heven m)
      · exact ⟨hodd, by rcases hodd with ⟨m, rfl⟩; omega⟩
    · intro hL
      have hL' : ∀ s : ℝ, L (2 - s) = 1 * L s := fun s => by rw [hL s]; ring
      have hodd : ∀ m, r ≠ 2 * m + 1 := by
        rintro m rfl
        exact hr ((part1 L 1 hL').2 rfl m)
      rcases Nat.even_or_odd r with heven | ⟨m, hm⟩
      · exact ⟨heven, fun hr1 => by rcases heven with ⟨m, rfl⟩; omega⟩
      · exact absurd hm (hodd m)
  · intro d ord
    constructor
    · intro h
      calc d = ∑ _σ : Fin d, 1 := by simp
        _ ≤ ∑ σ : Fin d, ord σ := Finset.sum_le_sum fun σ _ => h σ
    · intro h
      calc 2 * d = ∑ _σ : Fin d, 2 := by simp [mul_comm]
        _ ≤ ∑ σ : Fin d, ord σ := Finset.sum_le_sum fun σ _ => h σ
  · intro d val
    exact Finset.prod_eq_zero_iff.trans ⟨fun ⟨σ, _, h⟩ => ⟨σ, h⟩, fun ⟨σ, h⟩ => ⟨σ, Finset.mem_univ σ, h⟩⟩

end OMA.P_mo_381519

theorem OMA.solution : type_of% @OMA.S_mo_381519.main := OMA.P_mo_381519.main_proof
