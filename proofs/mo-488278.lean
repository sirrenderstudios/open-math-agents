import OMAStatements.S_mo_488278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g g₁ g₂ ρ
  have hc : ∀ (a : G) (σ : π →* G) (x : π), OMA.S_mo_488278.conjAct a σ x = a * σ x * a⁻¹ :=
    fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [hc]
  · ext x; simp [hc, mul_assoc]
  · rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hy
      have := DFunLike.congr_fun h x
      rw [hc] at this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · intro h
      ext x
      rw [hc, ← h (ρ x) (MonoidHom.mem_range.2 ⟨x, rfl⟩), mul_inv_cancel_right]
  · intro hg
    ext x
    rw [hc, ← (Subgroup.mem_center_iff.1 hg) (ρ x), mul_inv_cancel_right]
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hc]
    constructor
    · intro h
      have h2 : ρ x = g⁻¹ * (g * ρ x * g⁻¹) * g := by group
      rw [h2, h]; group
    · intro h
      rw [h]; group
