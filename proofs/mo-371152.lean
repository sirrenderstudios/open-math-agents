-- Upstream: statements/mo-371152.lean (declaration OMA.S_mo_371152.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_371152
import Mathlib

namespace OMA.S_mo_371152

open MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator

lemma sb_p1 : ¬ IntegrableOn (fun t : ℝ => Real.exp (-(0:ℝ)^2 * t) / Real.sqrt t) (Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-(1/2:ℝ))) (Ioi 1) := by
    refine (h.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have : (0:ℝ) < t := lt_trans zero_lt_one ht
    simp [Real.sqrt_eq_rpow, Real.rpow_neg this.le]
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).1 h1
  norm_num at this

lemma sb_p2 (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a^2 * t) / Real.sqrt t) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Real.exp (-a^2 * t) / Real.sqrt t) = Real.sqrt Real.pi * a⁻¹ := by
  have hfe : EqOn (fun t : ℝ => t ^ ((1/2:ℝ) - 1) * Real.exp (-(a^2 * t)))
      (fun t : ℝ => Real.exp (-a^2 * t) / Real.sqrt t) (Ioi 0) := by
    intro t ht
    simp only
    rw [Real.sqrt_eq_rpow, show (1/2:ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg (le_of_lt ht), neg_mul]
    rw [mul_comm]
    ring
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2)) (b := a^2) (by norm_num) one_pos (by positivity)
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt ht)]
    ring
  · rw [← setIntegral_congr_fun measurableSet_Ioi hfe,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity), Real.Gamma_one_half_eq]
    rw [show (1/a^2)^(1/2:ℝ) = a⁻¹ from ?_]
    · ring
    rw [one_div, Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]

lemma sb_p3 {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (D : κ → ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (j : κ) (i : ι) :
    comm a b D j i = harmonic a b D j i + raw a b D j i / (a i * b j * (a i + b j)) := by
  unfold comm harmonic raw
  rcases (ha i).eq_or_lt with h1 | h1 <;> rcases (hb j).eq_or_lt with h2 | h2
  · rw [← h1, ← h2]; simp
  · rw [← h1]; simp [h2.ne']
  · rw [← h2]; simp [h1.ne']
  · rw [if_neg h2.ne', if_neg h1.ne']
    field_simp
    ring

lemma sb_opnorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (z : n → ℝ) :
    Real.sqrt (∑ j, (∑ i, A j i * z i) ^ 2) ≤ ‖A‖ * Real.sqrt (∑ i, z i ^ 2) := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℝ).symm z)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa [Matrix.mulVec, dotProduct] using h


lemma sb_key {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (a : ι → ℝ) (b : κ → ℝ) (D : κ → ι → ℝ) (α β M : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    (ha : ∀ i, a i = 0 ∨ α ≤ a i) (hb : ∀ j, b j = 0 ∨ β ≤ b j)
    (hR : ∀ (s : Finset ι) (t : Finset κ),
        ‖(Matrix.of fun j : ↥t => fun i : ↥s => relative a b D j i)‖ ≤ M)
    (s : Finset ι) (u : ι → ℝ) (t : Finset κ) :
    ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) ^ 2 ≤
      (M / (α + β)) ^ 2 * ∑ i ∈ s, (u i) ^ 2 := by
  classical
  have ha0 : ∀ i, 0 ≤ a i := fun i => (ha i).elim (fun h => h.ge) (fun h => hα.le.trans h)
  have hb0 : ∀ j, 0 ≤ b j := fun j => (hb j).elim (fun h => h.ge) (fun h => hβ.le.trans h)
  let ap : ι → ℝ := fun i => if a i = 0 then α else a i
  let bp : κ → ℝ := fun j => if b j = 0 then β else b j
  have hap1 : ∀ i, α ≤ ap i := fun i => by
    simp only [ap]; split_ifs with h
    · exact le_rfl
    · exact (ha i).resolve_left h
  have hbp1 : ∀ j, β ≤ bp j := fun j => by
    simp only [bp]; split_ifs with h
    · exact le_rfl
    · exact (hb j).resolve_left h
  let R := relative a b D
  have hw : ∀ j i, weighted a b D j i = R j i / (ap i + bp j) := by
    intro j i
    simp only [R, weighted, relative, ap, bp]
    rw [sb_p3 a b D ha0 hb0 j i, add_sub_cancel_left]
    by_cases h1 : a i = 0 <;> by_cases h2 : b j = 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have p1 : 0 < a i := lt_of_le_of_ne (ha0 i) (Ne.symm h1)
      have p2 : 0 < b j := lt_of_le_of_ne (hb0 j) (Ne.symm h2)
      have p3 : a i + b j ≠ 0 := (add_pos p1 p2).ne'
      simp only [h1, h2, if_false]
      field_simp
  have hexp : ∀ c : ℝ, 0 < c → IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Ioi 0) :=
    fun c hc => integrableOn_exp_mul_Ioi (by linarith) 0
  have hexpI : ∀ c : ℝ, 0 < c → ∫ x in Ioi (0:ℝ), Real.exp (-c * x) = 1 / c := by
    intro c hc
    rw [integral_exp_mul_Ioi (by linarith) 0]
    simp
  have hpos : ∀ i j, 0 < ap i + bp j := fun i j => by linarith [hap1 i, hbp1 j]
  let g : κ → ℝ → ℝ := fun j x => ∑ i ∈ s, R j i * u i * Real.exp (-(ap i + bp j) * x)
  have hgI : ∀ j, IntegrableOn (g j) (Ioi 0) := fun j =>
    integrable_finsetSum _ (fun i _ => (hexp _ (hpos i j)).const_mul _)
  have hwg : ∀ j, (∑ i ∈ s, weighted a b D j i * u i) = ∫ x in Ioi (0:ℝ), g j x := by
    intro j
    simp only [g]
    rw [integral_finsetSum _ (fun i _ => (hexp _ (hpos i j)).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, hexpI _ (hpos i j), hw]
    ring
  set S := ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) ^ 2 with hSdef
  set U := ∑ i ∈ s, (u i) ^ 2 with hUdef
  have hS : S = ∫ x in Ioi (0:ℝ), ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) * g j x := by
    rw [integral_finsetSum _ (fun j _ => (hgI j).const_mul _), hSdef]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, ← hwg, sq]
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hpt : ∀ x ∈ Ioi (0:ℝ), ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) * g j x ≤
      M * Real.sqrt S * Real.sqrt U * Real.exp (-(α + β) * x) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    let y : κ → ℝ := fun j => (∑ i ∈ s, weighted a b D j i * u i) * Real.exp (-bp j * x)
    let z : ι → ℝ := fun i => u i * Real.exp (-ap i * x)
    let v : κ → ℝ := fun j => ∑ i ∈ s, R j i * z i
    have e1 : ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) * g j x = ∑ j ∈ t, y j * v j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [y, v, z, g, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show -(ap i + bp j) * x = -bp j * x + -ap i * x by ring, Real.exp_add]
      ring
    have ey : ∑ j ∈ t, y j ^ 2 ≤ Real.exp (-β * x) ^ 2 * S := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      simp only [y, mul_pow]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 (by nlinarith [hbp1 j])) 2
    have ez : ∑ i ∈ s, z i ^ 2 ≤ Real.exp (-α * x) ^ 2 * U := by
      rw [hUdef, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simp only [z, mul_pow]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.2 (by nlinarith [hap1 i])) 2
    have ev : ∑ j ∈ t, v j ^ 2 ≤ M ^ 2 * ∑ i ∈ s, z i ^ 2 := by
      have h := sb_opnorm (Matrix.of fun j : ↥t => fun i : ↥s => relative a b D j i)
        (fun i : ↥s => z i)
      simp only [Matrix.of_apply] at h
      rw [Finset.sum_coe_sort s (fun i => z i ^ 2)] at h
      have h2 : (∑ j : ↥t, (∑ i : ↥s, relative a b D j i * z i) ^ 2) = ∑ j ∈ t, v j ^ 2 := by
        rw [← Finset.sum_coe_sort t (fun j => v j ^ 2)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [v, R]
        rw [Finset.sum_coe_sort s (fun i => relative a b D j i * z i)]
      rw [h2] at h
      have hn := hR s t
      have hz0 : 0 ≤ ∑ i ∈ s, z i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hv0 : 0 ≤ ∑ j ∈ t, v j ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h3 : Real.sqrt (∑ j ∈ t, v j ^ 2) ≤ M * Real.sqrt (∑ i ∈ s, z i ^ 2) :=
        h.trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      rwa [mul_pow, Real.sq_sqrt hv0, Real.sq_sqrt hz0] at h4
    have cs := Finset.sum_mul_sq_le_sq_mul_sq t y v
    have hbig : (∑ j ∈ t, y j * v j) ^ 2 ≤
        (M * Real.sqrt S * Real.sqrt U * Real.exp (-(α + β) * x)) ^ 2 := by
      refine cs.trans ?_
      have ey0 : 0 ≤ ∑ j ∈ t, y j ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have ev0 : 0 ≤ ∑ j ∈ t, v j ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have : (M * Real.sqrt S * Real.sqrt U * Real.exp (-(α + β) * x)) ^ 2 =
          (Real.exp (-β * x) ^ 2 * S) * (M ^ 2 * (Real.exp (-α * x) ^ 2 * U)) := by
        rw [show -(α + β) * x = -β * x + -α * x by ring, Real.exp_add]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hU0]
        ring
      rw [this]
      exact mul_le_mul ey (ev.trans (mul_le_mul_of_nonneg_left ez (sq_nonneg _))) ev0
        (mul_nonneg (sq_nonneg _) hS0)
    rw [e1]
    have hr0 : 0 ≤ M * Real.sqrt S * Real.sqrt U * Real.exp (-(α + β) * x) := by positivity
    have := Real.abs_le_sqrt hbig
    rw [Real.sqrt_sq hr0] at this
    exact (le_abs_self _).trans this
  have hint : S ≤ M * Real.sqrt S * Real.sqrt U * (1 / (α + β)) := by
    have hab : 0 < α + β := by linarith
    calc S = ∫ x in Ioi (0:ℝ), ∑ j ∈ t, (∑ i ∈ s, weighted a b D j i * u i) * g j x := hS
      _ ≤ ∫ x in Ioi (0:ℝ), M * Real.sqrt S * Real.sqrt U * Real.exp (-(α + β) * x) :=
          setIntegral_mono_on (integrable_finsetSum _ (fun j _ => (hgI j).const_mul _))
            ((hexp _ hab).const_mul _) measurableSet_Ioi hpt
      _ = M * Real.sqrt S * Real.sqrt U * (1 / (α + β)) := by
          rw [integral_const_mul, hexpI _ hab]
  set q := Real.sqrt S with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqS : q ^ 2 = S := Real.sq_sqrt hS0
  set c := M / (α + β) * Real.sqrt U with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : q * q ≤ c * q := by
    rw [← sq, hqS, hc]
    calc S ≤ M * q * Real.sqrt U * (1 / (α + β)) := hint
      _ = M / (α + β) * Real.sqrt U * q := by ring
  have hqc : q ≤ c := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have : c * q < q * q := mul_lt_mul_of_pos_right hcon (lt_of_le_of_lt hc0 hcon)
    linarith
  have := pow_le_pow_left₀ hq0 hqc 2
  rw [hqS, hc, mul_pow, Real.sq_sqrt hU0] at this
  exact this

theorem sb_main : type_of% @main := by
  refine ⟨sb_p1, sb_p2, fun a b D ha hb j i => sb_p3 a b D ha hb j i, ?_⟩
  intro ι κ _ _ a b D α β M hα hβ hM ha hb hR s u
  have hk := sb_key a b D α β M hα hβ hM ha hb hR s u
  exact ⟨summable_of_sum_le (fun j => sq_nonneg _) hk,
    Real.tsum_le_of_sum_le (fun j => sq_nonneg _) hk⟩

end OMA.S_mo_371152

theorem OMA.solution : type_of% @OMA.S_mo_371152.main := OMA.S_mo_371152.sb_main
