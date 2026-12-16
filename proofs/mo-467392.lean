-- Upstream: statements/mo-467392.lean (declaration OMA.S_mo_467392.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_467392
import Mathlib

open OMA.S_mo_467392

namespace OMA.Aux467392

lemma single_mem (a : ℤ → ℂ) (k : ℤ) :
    ((lp.single 2 k (1 : ℂ) : H), (lp.single 2 k (a k) : H)) ∈ diagonal a := by
  intro j
  change (lp.single (E := fun _ : ℤ => ℂ) 2 k (a k)) j =
    a j * (lp.single (E := fun _ : ℤ => ℂ) 2 k (1 : ℂ)) j
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma adj (a : ℤ → ℂ) : (diagonal a).adjoint = diagonal (fun k => star (a k)) := by
  ext ⟨y, z⟩
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h k
    have := h _ _ (single_mem a k)
    rw [lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply, RCLike.inner_apply,
      map_one, mul_one] at this
    have h2 := sub_eq_zero.mp this
    simp only [Complex.star_def]
    rw [← h2, mul_comm]
  · intro h x w hxw
    simp only [lp.inner_eq_tsum]
    rw [sub_eq_zero]
    congr 1
    funext k
    change inner ℂ (w k) (y k) = inner ℂ (x k) (z k)
    rw [hxw k, h k]
    simp only [RCLike.inner_apply, map_mul, Complex.star_def]
    ring

end OMA.Aux467392

open OMA.Aux467392 in
theorem OMA.solution : type_of% @OMA.S_mo_467392.main := by
  intro c hc
  have sp1 : spinodal 1 = -1 := by simp [spinodal]; norm_num
  have sp2 : spinodal 2 = 8 := by simp [spinodal]; norm_num
  have dr1 : drift c 1 = Complex.I * (c : ℂ) := by simp [drift]
  have hinner : ∀ (k : ℤ) (s : ℂ), inner ℂ (lp.single 2 k (1 : ℂ) : H) (lp.single 2 k s : H) = s := by
    intro k s
    rw [lp.inner_single_left]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adj]
    congr 1
    funext k
    simp only [drift, Pi.neg_apply, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  · rw [adj]
    congr 1
    funext k
    simp only [spinodal, Complex.star_def, Complex.conj_ofReal]
  · rw [adj]
    intro heq
    have hm := single_mem (spatial c) 1
    rw [← heq] at hm
    have h1 := hm 1
    change (lp.single (E := fun _ : ℤ => ℂ) 2 1 (spatial c 1)) 1 =
      star (spatial c 1) * (lp.single (E := fun _ : ℤ => ℂ) 2 1 (1 : ℂ)) 1 at h1
    simp only [lp.single_apply, Pi.single_apply, if_true, mul_one] at h1
    have h2 := congrArg Complex.im h1
    simp [spatial, drift, spinodal] at h2
    norm_num at h2
    exact hc (by linarith)
  · intro x y
    constructor
    · intro hxy
      have hb : ∀ k, ‖drift c k * x k‖ ≤ ‖y k‖ ∧ ‖spinodal k * x k‖ ≤ ‖y k‖ := by
        intro k
        rw [hxy k]
        simp only [norm_mul]
        have hd : ‖drift c k‖ ≤ ‖spatial c k‖ ∧ ‖spinodal k‖ ≤ ‖spatial c k‖ := by
          have e : spatial c k = ⟨(k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 2, c * k⟩ := by
            apply Complex.ext <;> simp only [spatial, drift, spinodal, Pi.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
          have e1 : drift c k = ⟨0, c * k⟩ := by
            apply Complex.ext <;> simp only [drift, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
          have e2 : spinodal k = ⟨(k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 2, 0⟩ := by
            apply Complex.ext <;> simp only [spinodal, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
          rw [e, e1, e2]
          simp only [Complex.norm_def, Complex.normSq_mk]
          constructor <;> apply Real.sqrt_le_sqrt <;> nlinarith [sq_nonneg (c * k),
            sq_nonneg ((k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 2)]
        exact ⟨mul_le_mul_of_nonneg_right hd.1 (norm_nonneg _),
          mul_le_mul_of_nonneg_right hd.2 (norm_nonneg _)⟩
      have hsum := (lp.memℓp y).summable (p := 2) (by norm_num)
      have m1 : Memℓp (fun k => drift c k * x k) 2 := by
        apply memℓp_gen
        refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
        exact Real.rpow_le_rpow (norm_nonneg _) (hb k).1 (by norm_num)
      have m2 : Memℓp (fun k => spinodal k * x k) 2 := by
        apply memℓp_gen
        refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum
        exact Real.rpow_le_rpow (norm_nonneg _) (hb k).2 (by norm_num)
      refine ⟨⟨_, m1⟩, ⟨_, m2⟩, fun k => rfl, fun k => rfl, ?_⟩
      ext k
      change y k = drift c k * x k + spinodal k * x k
      rw [hxy k]
      simp only [spatial, Pi.add_apply]
      ring
    · rintro ⟨v, w, hv, hw, rfl⟩ k
      change v k + w k = spatial c k * x k
      rw [hv k, hw k]
      simp only [spatial, Pi.add_apply]
      ring
  · refine ⟨_, _, single_mem spinodal 1, ?_⟩
    rw [hinner, sp1]; norm_num
  · refine ⟨_, _, single_mem spinodal 2, ?_⟩
    rw [hinner, sp2]; norm_num
  · refine ⟨_, _, single_mem (spatial c) 1, ?_⟩
    rintro ⟨v, w, hy, hv, hw⟩
    have := congrArg (fun u => (inner ℂ (lp.single 2 1 (1 : ℂ) : H) u).re) hy
    simp only [inner_add_right, Complex.add_re, hinner] at this
    have hs : (spatial c 1).re = -1 := by simp [spatial, drift, spinodal]; norm_num
    linarith
