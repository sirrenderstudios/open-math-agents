import OMAStatements.S_mo_236043
import Mathlib

open OMA.S_mo_236043

theorem OMA.solution : type_of% @OMA.S_mo_236043.main := by
  intro m C
  have hmem : ∀ y, y ∈ dualCone C ↔ ∀ x ∈ C, 0 ≤ inner ℝ x y := fun y => Iff.rfl
  have hadd : ∀ y ∈ dualCone C, ∀ z ∈ dualCone C, y + z ∈ dualCone C := by
    intro y hy z hz x hx
    rw [inner_add_right]
    exact add_nonneg (hy x hx) (hz x hx)
  have hsmul : ∀ y ∈ dualCone C, ∀ r : ℝ, 0 ≤ r → r • y ∈ dualCone C := by
    intro y hy r hr x hx
    rw [real_inner_smul_right]
    exact mul_nonneg hr (hy x hx)
  have hzero : (0 : EuclideanSpace ℝ (Fin m)) ∈ dualCone C := by
    intro x hx
    rw [inner_zero_right]
  refine ⟨?_, ?_, hzero, hsmul, hadd, ?_⟩
  · have e : dualCone C = ⋂ x ∈ C, {y : EuclideanSpace ℝ (Fin m) | 0 ≤ inner ℝ x y} := by
      ext y
      simp [hmem]
    rw [e]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop)
  · intro y hy z hz a b ha hb hab
    exact hadd _ (hsmul y hy a ha) _ (hsmul z hz b hb)
  · refine ⟨{ carrier := {a : Fin m → ℤ | WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) ∈ dualCone C}, add_mem' := ?_, zero_mem' := ?_ }, fun a => Iff.rfl⟩
    · intro a b ha hb
      have e : WithLp.toLp 2 (fun i : Fin m => ((a + b) i : ℝ)) =
          WithLp.toLp 2 (fun i : Fin m => (a i : ℝ)) + WithLp.toLp 2 (fun i : Fin m => (b i : ℝ)) := by
        ext i
        simp
      show WithLp.toLp 2 (fun i : Fin m => ((a + b) i : ℝ)) ∈ dualCone C
      rw [e]
      exact hadd _ ha _ hb
    · have e : WithLp.toLp 2 (fun i : Fin m => (((0 : Fin m → ℤ)) i : ℝ)) =
          (0 : EuclideanSpace ℝ (Fin m)) := by
        ext i
        simp
      show WithLp.toLp 2 (fun i : Fin m => (((0 : Fin m → ℤ)) i : ℝ)) ∈ dualCone C
      rw [e]
      exact hzero
