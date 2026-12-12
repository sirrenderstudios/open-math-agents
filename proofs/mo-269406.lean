-- Upstream: statements/mo-269406.lean (declaration OMA.S_mo_269406.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_269406
import Mathlib

open OMA.S_mo_269406

theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro A _ l h0 hsub
  have hs : ∀ h : A, Subadditive (fun n : ℕ => l (n • h)) := by
    intro h m n
    simp only [add_nsmul]
    exact hsub _ _
  have hb : ∀ h : A, BddBelow (Set.range fun n : ℕ => (fun n : ℕ => l (n • h)) n / n) := by
    intro h
    exact ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (h0 _) (Nat.cast_nonneg n)⟩
  have ht : ∀ h : A, Filter.Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) Filter.atTop
      (nhds (hs h).lim) := fun h => (hs h).tendsto_lim (hb h)
  refine ⟨fun h => (hs h).lim, ht, ?_, ?_, ?_⟩
  · intro h
    refine ⟨ge_of_tendsto' (ht h) (fun n => div_nonneg (h0 _) (Nat.cast_nonneg n)), ?_⟩
    have := (hs h).lim_le_div (hb h) (n := 1) one_ne_zero
    simpa using this
  · intro h1 h2
    refine le_of_tendsto_of_tendsto' (ht (h1 + h2)) ((ht h1).add (ht h2)) (fun n => ?_)
    rw [← add_div, smul_add]
    exact div_le_div_of_nonneg_right (hsub _ _) (Nat.cast_nonneg n)
  · intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h00 : Filter.Tendsto (fun n : ℕ => l (n • ((0 : ℕ) • h)) / (n : ℝ)) Filter.atTop (nhds 0) := by
        simp only [zero_smul, smul_zero]
        exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have := tendsto_nhds_unique (ht ((0 : ℕ) • h)) h00
      show (hs ((0 : ℕ) • h)).lim = _
      rw [this]
      simp
    · have h1 : Filter.Tendsto (fun n : ℕ => l ((n * k) • h) / ((n * k : ℕ) : ℝ)) Filter.atTop
          (nhds (hs h).lim) :=
        (ht h).comp (Filter.tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) Filter.tendsto_id)
      have h2 := h1.const_mul (k : ℝ)
      have h3 : (fun n : ℕ => l (n • (k • h)) / (n : ℝ)) =
          fun n : ℕ => (k : ℝ) * (l ((n * k) • h) / ((n * k : ℕ) : ℝ)) := by
        funext n
        rw [← mul_smul]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : (k : ℝ) ≠ 0 := by positivity
          have : (n : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp
      exact tendsto_nhds_unique (ht (k • h)) (h2.congr (fun n => (congrFun h3 n).symm))
