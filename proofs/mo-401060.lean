-- Upstream: statements/mo-401060.lean (declaration OMA.S_mo_401060.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_401060
import Mathlib

open OMA.S_mo_401060

theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hw : Memℓp (fun n : ℕ => ((1 / 2 : ℂ)) ^ n) 2 := by
      refine memℓp_gen ?_
      have : (fun n : ℕ => ‖((1 / 2 : ℂ)) ^ n‖ ^ (ENNReal.toReal 2)) = fun n => ((1 / 4 : ℝ)) ^ n := by
        funext n
        rw [show ENNReal.toReal 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow, ← pow_mul,
          mul_comm, pow_mul]
        norm_num
      rw [this]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let w : Fock := ⟨_, hw⟩
    let A : Fock →L[ℂ] Fock := (innerSL ℂ (lp.single 2 0 (1 : ℂ) : Fock)).smulRight w
    obtain ⟨P, -, hP⟩ := h A
    have hcoord : ∀ (v : FiniteParticles) (N : ℕ), (includeFinite v : ℕ → ℂ) N = v N := by
      intro v N
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [hf, hg]
      | single n c =>
        simp only [includeFinite, Finsupp.linearCombination_single]
        rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Finsupp.single_apply]
        by_cases hn : n = N
        · subst hn; simp
        · simp [hn, Ne.symm hn]
    set v := P (Finsupp.single 0 1)
    obtain ⟨N, hN⟩ : ∃ N, N ∉ v.support :=
      ⟨v.support.sup id + 1, fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)⟩
    have h1 := congrArg (fun f : Fock => (f : ℕ → ℂ) N) (hP (Finsupp.single 0 1))
    have hA : A (includeFinite (Finsupp.single 0 1)) = w := by
      simp [A, includeFinite, Finsupp.linearCombination_single]
    simp only [hA, hcoord] at h1
    rw [Finsupp.notMem_support_iff.mp hN] at h1
    have : (w : ℕ → ℂ) N = (1 / 2 : ℂ) ^ N := rfl
    rw [this] at h1
    exact pow_ne_zero N (by norm_num) h1
  · have e1 : ∀ (E t : ℝ) (n : ℕ) (c : ℂ), evolve E t (Finsupp.single n c) =
        Finsupp.single n (c * Complex.exp (((-(t * E) : ℝ) : ℂ) * Complex.I) ^ n) := by
      intro E t n c
      simp only [evolve, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    have c1 : ∀ (f : ℂ) (n : ℕ) (c : ℂ), create f (Finsupp.single n c) =
        Finsupp.single (n + 1) (c * ((Real.sqrt (n + 1) : ℂ) * f)) := by
      intro f n c
      simp only [create, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    have h0 := h 1 (Real.pi / 2) [1]
    simp only [List.length_singleton, List.prod_singleton, List.foldr_cons, List.foldr_nil,
      heisenbergCreate, LinearMap.comp_apply, e1, c1] at h0
    have h1 := congrArg (fun v : FiniteParticles => v 1) h0
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, pow_one, pow_zero, Nat.factorial_one,
      Nat.cast_one, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
      mul_one, smul_eq_mul] at h1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    have h2 := congrArg Complex.im h1
    simp [Real.cos_neg, Real.sin_neg] at h2
    norm_num at h2
