-- Upstream: statements/mo-364548.lean (declaration OMA.S_mo_364548.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_364548
import Mathlib

open OMA.S_mo_364548

namespace OMA.S_mo_364548.Aux

theorem list_comm {d : ℕ} (x : End d) (y : List (End d))
    (h : ∀ z ∈ y, x * z = -(z * x)) :
    x * y.prod = (-1 : ℂ) ^ y.length • (y.prod * x) := by
  induction y with
  | nil => simp
  | cons z t ih =>
    rw [List.prod_cons, ← mul_assoc, h z (by simp), List.length_cons, pow_succ]
    rw [neg_mul, mul_assoc, ih (fun w hw => h w (by simp [hw]))]
    rw [mul_smul_comm, ← mul_assoc]
    simp [neg_smul]

end OMA.S_mo_364548.Aux

open OMA.S_mo_364548.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_364548.main := by
  intro m d c g b hgg hcc hanti hgc hcb a
  have hblade_g : ∀ s : Finset (Fin (2 * m)),
      g * blade c s = (-1 : ℂ) ^ s.card • (blade c s * g) := by
    intro s
    unfold blade
    rw [list_comm g _ (by
      intro z hz
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      exact hgc j)]
    simp
  have hblade_c : ∀ (s : Finset (Fin (2 * m))) (j : Fin (2 * m)), j ∉ s →
      c j * blade c s = (-1 : ℂ) ^ s.card • (blade c s * c j) := by
    intro s j hj
    unfold blade
    rw [list_comm (c j) _ (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
      have : j ≠ i := by
        rintro rfl
        exact hj (by simpa using hi)
      exact hanti j i this)]
    simp
  have hzero : ∀ s : Finset (Fin (2 * m)), s ≠ Finset.univ →
      Matrix.trace (g * blade c s * b) = 0 := by
    intro s hs
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra hcon
      push Not at hcon
      exact hs (Finset.eq_univ_iff_forall.mpr hcon)
    set B := blade c s
    set σ : ℂ := (-1) ^ s.card
    have hσ : σ * σ = 1 := by
      simp only [σ, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hgBg : g * B * g = σ • B := by
      rw [hblade_g s, smul_mul_assoc, mul_assoc, hgg, mul_one]
    have e1 : c j * g = -(g * c j) := by rw [hgc j, neg_neg]
    have e2 : c j * B = σ • (B * c j) := hblade_c s j hj
    have e3 : c j * b = g * b * g * c j := hcb j
    have e4 : c j * c j = -1 := hcc j
    have key : c j * (g * B * b * c j) = B * b * g := by
      calc c j * (g * B * b * c j) = (c j * g) * B * b * c j := by simp only [mul_assoc]
        _ = -(g * (c j * B) * b * c j) := by rw [e1]; simp only [neg_mul, mul_assoc]
        _ = -(σ • (g * B * (c j * b) * c j)) := by
            rw [e2]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = -(σ • (g * B * g * b * g * (c j * c j))) := by rw [e3]; simp only [mul_assoc]
        _ = σ • (g * B * g * b * g) := by rw [e4]; simp
        _ = σ • ((σ • B) * b * g) := by rw [hgBg]
        _ = (σ * σ) • (B * b * g) := by simp only [smul_mul_assoc, smul_smul]
        _ = B * b * g := by rw [hσ, one_smul]
    have t1 : Matrix.trace (g * B * b) = - Matrix.trace (g * B * b * c j * c j) := by
      rw [mul_assoc (g * B * b), e4]; simp
    have t2 : Matrix.trace (g * B * b * c j * c j) = Matrix.trace (B * b * g) := by
      rw [Matrix.trace_mul_comm, key]
    have t3 : Matrix.trace (B * b * g) = Matrix.trace (g * B * b) := by
      rw [Matrix.trace_mul_comm, ← mul_assoc]
    rw [t2, t3] at t1
    linear_combination t1 / 2
  unfold supertrace cliffordAction relativeSupertrace chirality berezin
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single Finset.univ]
  · simp only [supertrace, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have h1 : (-2 * Complex.I) * 2⁻¹ * Complex.I = 1 := by
      field_simp; rw [Complex.I_sq]; ring
    set T := Matrix.trace (g * (blade c Finset.univ * b))
    have h2 : (-2 * Complex.I) ^ m * (2 : ℂ)⁻¹ ^ m * Complex.I ^ m = 1 := by
      rw [← mul_pow, ← mul_pow, h1, one_pow]
    linear_combination (-(a Finset.univ * T)) * h2
  · intro s _ hs
    rw [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, ← mul_assoc, hzero s hs, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
