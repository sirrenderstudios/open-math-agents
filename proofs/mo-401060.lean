-- Upstream: statements/mo-401060.lean (declaration OMA.S_mo_401060.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_401060
import Mathlib

open OMA.S_mo_401060

theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  have hinc : ∀ (z : FiniteParticles) (n : ℕ), (includeFinite z : Fock) n = z n := by
    intro z n
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, lp.coeFn_add, Pi.add_apply, ha, hb, Finsupp.add_apply]
    | single k a =>
      simp only [includeFinite, Finsupp.linearCombination_single, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply, smul_eq_mul, Finsupp.single_apply, Pi.single_apply]
      by_cases h : n = k
      · subst h; simp
      · simp [h, Ne.symm h]
  have hmem : Memℓp (fun n : ℕ => ((1 / 2 : ℂ) ^ n)) 2 := by
    apply memℓp_gen
    have : (fun n : ℕ => ‖(1 / 2 : ℂ) ^ n‖ ^ ((2 : ENNReal).toReal)) = fun n => (1 / 4 : ℝ) ^ n := by
      funext n
      rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
        ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [this]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · intro h
    let y : Fock := ⟨_, hmem⟩
    let e0 : Fock := lp.single 2 0 1
    obtain ⟨P, _, hP⟩ := h ((innerSL ℂ e0).smulRight y)
    have key := hP (Finsupp.single 0 1)
    have he : includeFinite (Finsupp.single 0 1) = e0 := by
      simp [includeFinite, e0]
    rw [he] at key
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at key
    rw [show e0 = lp.single 2 0 1 from rfl, lp.inner_single_left] at key
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (P (Finsupp.single 0 1)).support
    have := congrArg (fun f : Fock => f n) key
    simp only [lp.coeFn_smul, Pi.smul_apply, hinc] at this
    rw [Finsupp.notMem_support_iff.mp hn] at this
    simp [y, lp.single_apply] at this
  · intro h
    have hev : ∀ (E t : ℝ) (n : ℕ) (c : ℂ), evolve E t (Finsupp.single n c) =
        Finsupp.single n (c * Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) ^ n) := by
      intro E t n c
      simp only [evolve, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    have hcr : ∀ (f : ℂ) (n : ℕ) (c : ℂ), create f (Finsupp.single n c) =
        Finsupp.single (n + 1) (c * ((Real.sqrt (n + 1) : ℂ) * f)) := by
      intro f n c
      simp only [create, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    have hA : Complex.exp (((-(Real.pi / 2 * 1) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hB : Complex.exp (((-(-(Real.pi / 2) * 1) : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_one, neg_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have := h 1 (Real.pi / 2) [1]
    simp only [List.length_singleton, List.prod_singleton, List.foldr, heisenbergCreate,
      LinearMap.comp_apply, hev, hcr, hA, hB] at this
    have := congrArg (fun g : FiniteParticles => g 1) this
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same] at this
    norm_num at this
    have h2 := congrArg Complex.im this
    simp at h2
    norm_num at h2
