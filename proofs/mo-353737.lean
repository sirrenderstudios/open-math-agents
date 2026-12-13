import OMAStatements.S_mo_353737
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353737.main) := by
  intro h
  let f : ℕ → (Fin 2 × ℝ) → (Fin 3 → ℝ) := fun n x =>
    if x.1 = 0 then ![x.2, 0, 0] else ![0, x.2, 1 / ((n : ℝ) + 1)]
  let g : (Fin 2 × ℝ) → (Fin 3 → ℝ) := fun x =>
    if x.1 = 0 then ![x.2, 0, 0] else ![0, x.2, 0]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have f0 : ∀ n t, f n (0, t) = ![t, 0, 0] := fun n t => by simp [f]
  have f1 : ∀ n t, f n (1, t) = ![0, t, 1 / ((n : ℝ) + 1)] := fun n t => by simp [f]
  have g0 : ∀ t, g (0, t) = ![t, 0, 0] := fun t => by simp [g]
  have g1 : ∀ t, g (1, t) = ![0, t, 0] := fun t => by simp [g]
  have hinj : ∀ n, Function.Injective (f n) := by
    rintro n ⟨i, t⟩ ⟨j, s⟩ hfg
    obtain rfl | rfl := two i <;> obtain rfl | rfl := two j
    · rw [f0, f0] at hfg
      have := congrFun hfg 0
      simp at this
      rw [this]
    · rw [f0, f1] at hfg
      have := congrFun hfg 2
      simp only [Matrix.cons_val] at this
      exact absurd this (hpos n).ne
    · rw [f1, f0] at hfg
      have := congrFun hfg 2
      simp only [Matrix.cons_val] at this
      exact absurd this.symm (hpos n).ne
    · rw [f1, f1] at hfg
      have := congrFun hfg 1
      simp at this
      rw [this]
  have hline : ∀ n i, ∃ (p v : Fin 3 → ℝ),
      (∑ k : Fin 3, (v k) ^ 2 = 1) ∧ ∀ t : ℝ, f n (i, t) = fun k => p k + t * v k := by
    intro n i
    obtain rfl | rfl := two i
    · refine ⟨0, ![1, 0, 0], by simp [Fin.sum_univ_three], fun t => ?_⟩
      rw [f0]; funext k; fin_cases k <;> simp
    · refine ⟨![0, 0, 1 / ((n : ℝ) + 1)], ![0, 1, 0], by simp [Fin.sum_univ_three], fun t => ?_⟩
      rw [f1]; funext k; fin_cases k <;> simp
  have hunif : TendstoUniformly f g Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    rintro ⟨i, t⟩
    obtain rfl | rfl := two i
    · rw [g0, f0]; simpa using hε
    · rw [g1, f1, dist_pi_lt_iff hε]
      intro k
      fin_cases k
      · simpa using hε
      · simpa using hε
      · show dist (0 : ℝ) (1 / ((n : ℝ) + 1)) < ε
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (hpos n)]
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        linarith
  have hg := h f g hinj hline hunif
  have e : g (0, 0) = g (1, 0) := by
    rw [g0, g1]
  have := hg e
  simp at this
