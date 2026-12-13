-- Upstream: statements/mo-460951.lean (declaration OMA.S_mo_460951.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_460951
import Mathlib

open OMA.S_mo_460951

theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖q‖ hp1
    refine ⟨k, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    show ‖(p ^ k) • q‖ ≤ 1
    rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have : (0 : ℝ) < (p : ℝ) ^ k := by positivity
    rw [inv_mul_le_iff₀ this]; linarith
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨((q / p : ℚ_[p]) : Prufer p), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    congr 1
    field_simp
