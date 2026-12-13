import OMAStatements.S_mo_486889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486889.main := by
  intro f hf
  by_contra hne
  push_neg at hne
  obtain ⟨a, ha⟩ := hne
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hF : ∀ x, HasDerivAt (fun t => ∫ s in a..t, f s) (f x) x := fun x =>
    (hcont.integral_hasStrictDerivAt a x).hasDerivAt
  have hu : ∀ x, HasDerivAt (fun t => f t * (1 + (t - a) * f a) - f a)
      (-(f x) ^ 2 * (1 + (x - a) * f a) + f x * f a) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 + (t - a) * f a) (f a) x := by
      have h2 : HasDerivAt (fun t : ℝ => (t - a) * f a) (1 * f a) x :=
        ((hasDerivAt_id x).sub_const a).mul_const (f a)
      rw [one_mul] at h2
      exact h2.const_add 1
    exact ((hf x).mul h1).sub_const (f a)
  have hprod : ∀ x, HasDerivAt
      (fun t => (f t * (1 + (t - a) * f a) - f a) * Real.exp (∫ s in a..t, f s)) 0 x := by
    intro x
    have h1 : HasDerivAt
        (fun t => (f t * (1 + (t - a) * f a) - f a) * Real.exp (∫ s in a..t, f s))
        ((-(f x) ^ 2 * (1 + (x - a) * f a) + f x * f a) * Real.exp (∫ s in a..x, f s) +
          (f x * (1 + (x - a) * f a) - f a) * (Real.exp (∫ s in a..x, f s) * f x)) x :=
      (hu x).mul ((hF x).exp)
    have e : (-(f x) ^ 2 * (1 + (x - a) * f a) + f x * f a) * Real.exp (∫ s in a..x, f s) +
          (f x * (1 + (x - a) * f a) - f a) * (Real.exp (∫ s in a..x, f s) * f x) = 0 := by
      ring
    rw [e] at h1
    exact h1
  have hconst : ∀ x, (f x * (1 + (x - a) * f a) - f a) * Real.exp (∫ s in a..x, f s) =
      (f a * (1 + (a - a) * f a) - f a) * Real.exp (∫ s in a..a, f s) := by
    intro x
    exact is_const_of_deriv_eq_zero (fun t => (hprod t).differentiableAt)
      (fun t => (hprod t).deriv) x a
  have h0 := hconst (a - 1 / f a)
  have e0 : (a - 1 / f a - a) * f a = -1 := by
    rw [sub_right_comm, sub_self, zero_sub, neg_mul, one_div, inv_mul_cancel₀ ha]
  have e1 : 1 + (a - 1 / f a - a) * f a = 0 := by rw [e0]; norm_num
  rw [e1] at h0
  simp at h0
  exact ha h0
