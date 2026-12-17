-- Upstream: statements/mo-160065.lean (declaration OMA.S_mo_160065.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_160065
import Mathlib

open OMA.S_mo_160065

namespace OMA.P_mo_160065

open Polynomial Filter Topology

theorem eval_map_eval (H : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    (H.map (evalRingHom x)).eval y = (H.eval (C y)).eval x := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

theorem realSlice_eval (F : Polynomial (Polynomial ℚ)) (x y : ℝ) :
    (realSlice F x).eval y = ((F.map (mapRingHom (algebraMap ℚ ℝ))).eval (C y)).eval x := by
  unfold realSlice
  rw [← Polynomial.map_map, eval_map_eval]

theorem cont_slice (F : Polynomial (Polynomial ℚ)) (y : ℝ) :
    Continuous (fun x => (realSlice F x).eval y) := by
  simp_rw [realSlice_eval]
  exact Polynomial.continuous _

theorem ratSlice_map (F : Polynomial (Polynomial ℚ)) (r : ℚ) :
    (ratSlice F r).map (algebraMap ℚ ℝ) = realSlice F r := by
  unfold ratSlice realSlice
  rw [Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

theorem mod5 : ∀ a b c : ZMod 5, a ^ 4 + b ^ 4 = 3 * c ^ 4 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide

theorem descent : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → x ^ 4 + y ^ 4 = 3 * z ^ 4 →
    x = 0 ∧ y = 0 ∧ z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn h
    by_cases hz : z = 0
    · subst hz
      have h1 : 0 ≤ x ^ 4 := by positivity
      have h2 : 0 ≤ y ^ 4 := by positivity
      have hx : x ^ 4 = 0 := by nlinarith
      have hy : y ^ 4 = 0 := by nlinarith
      exact ⟨pow_eq_zero_iff (by norm_num) |>.mp hx, pow_eq_zero_iff (by norm_num) |>.mp hy, rfl⟩
    · have h5 := mod5 (x : ZMod 5) y z (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 5) h)
      obtain ⟨hx, hy, hz5⟩ := h5
      obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx
      obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hy
      obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp hz5
      have h' : a ^ 4 + b ^ 4 = 3 * c ^ 4 := by
        push_cast at h
        have h625 : (625 : ℤ) * (a ^ 4 + b ^ 4) = 625 * (3 * c ^ 4) := by linear_combination h
        exact mul_left_cancel₀ (by norm_num) h625
      have hc : c ≠ 0 := by rintro rfl; simp at hz
      have hlt : c.natAbs < n := by
        rw [← hn, Int.natAbs_mul]; have := Int.natAbs_pos.mpr hc; simp; omega
      exact absurd (ih _ hlt a b c rfl h').2.2 hc

end OMA.P_mo_160065

open OMA.P_mo_160065 Polynomial Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_160065.main := by
  refine ⟨⟨fun x y z h => descent _ x y z rfl h, ?_⟩, ?_, ?_⟩
  · have hdeg : (C (2:ℚ) * X ^ 4 - C 4 * X ^ 2 + 1).natDegree = 4 := by compute_degree!
    have heval : ∀ α : ℝ, ((C (2:ℚ) * X ^ 4 - C 4 * X ^ 2 + 1).map (algebraMap ℚ ℝ)).eval α =
        2 * α ^ 4 - 4 * α ^ 2 + 1 := by
      intro α; simp
    dsimp only
    refine ⟨hdeg, ?_, ?_⟩
    · unfold HasAllRealRoots
      rw [hdeg]
      have hq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hq0 : 0 < √2 := by positivity
      have hq2 : √2 < 2 := by nlinarith
      have ht2 : 0 < 1 - √2 / 2 := by linarith
      have hs1 : (√(1 + √2 / 2)) ^ 2 = 1 + √2 / 2 := Real.sq_sqrt (by linarith)
      have hs2 : (√(1 - √2 / 2)) ^ 2 = 1 - √2 / 2 := Real.sq_sqrt (by linarith)
      have hs2p : 0 < √(1 - √2 / 2) := Real.sqrt_pos.mpr ht2
      have hs12 : √(1 - √2 / 2) < √(1 + √2 / 2) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      refine ⟨![-√(1 + √2 / 2), -√(1 - √2 / 2), √(1 - √2 / 2), √(1 + √2 / 2)], ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i <;> simp <;> linarith
      · intro i
        rw [heval]
        fin_cases i <;> simp
        · linear_combination (2 * ((√(1 + √2 / 2)) ^ 2 + (1 + √2 / 2)) - 4) * hs1 + (1/2) * hq
        · linear_combination (2 * ((√(1 - √2 / 2)) ^ 2 + (1 - √2 / 2)) - 4) * hs2 + (1/2) * hq
        · linear_combination (2 * ((√(1 - √2 / 2)) ^ 2 + (1 - √2 / 2)) - 4) * hs2 + (1/2) * hq
        · linear_combination (2 * ((√(1 + √2 / 2)) ^ 2 + (1 + √2 / 2)) - 4) * hs1 + (1/2) * hq
    · intro α hα
      rw [heval] at hα
      linear_combination (8 * α ^ 8 - 32 * α ^ 6 + 40 * α ^ 4 - 12 * α ^ 2 - 3) * hα
  · intro f x0 hpos
    have hc : ContinuousAt (fun x => (f.map (algebraMap ℚ ℝ)).eval x) x0 :=
      (Polynomial.continuous _).continuousAt
    have hev : ∀ᶠ x in 𝓝 x0, 0 < (f.map (algebraMap ℚ ℝ)).eval x :=
      hc.eventually (eventually_gt_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have hr' := hball (show dist (r : ℝ) x0 < δ by rw [Real.dist_eq]; exact hr)
    have hcast : (f.map (algebraMap ℚ ℝ)).eval (r : ℝ) = ((f.eval r : ℚ) : ℝ) := by
      have := Polynomial.eval₂_at_apply (p := f) (algebraMap ℚ ℝ) r
      rw [Polynomial.eval_map]
      simpa using this
    rw [hcast] at hr'
    have hdeg2 : (X ^ 2 - C (f.eval r)).natDegree = 2 := natDegree_X_pow_sub_C
    unfold HasAllRealRoots
    rw [hdeg2]
    have hsq : (√((f.eval r : ℚ) : ℝ)) ^ 2 = ((f.eval r : ℚ) : ℝ) := Real.sq_sqrt hr'.le
    have hsp : 0 < √((f.eval r : ℚ) : ℝ) := Real.sqrt_pos.mpr hr'
    refine ⟨![-√((f.eval r : ℚ) : ℝ), √((f.eval r : ℚ) : ℝ)], ?_, ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      simp
      first | linarith | exact_mod_cast hr'
    · intro i
      fin_cases i <;> simp <;> linarith
  · rintro F hF hd x0 ⟨ρ, hρ, hρroot⟩
    have hq0monic : (realSlice F x0).Monic := hF.map _
    have hq0deg : (realSlice F x0).natDegree = F.natDegree := hF.natDegree_map _
    have hpmonic : (∏ i : Fin F.natDegree, (X - C (ρ i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hpdeg : (∏ i : Fin F.natDegree, (X - C (ρ i))).natDegree = F.natDegree := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hfac : realSlice F x0 = ∏ i : Fin F.natDegree, (X - C (ρ i)) := by
      apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image ρ)
      · rw [Finset.card_image_of_injective _ hρ.injective, Finset.card_univ, Fintype.card_fin]
        calc (realSlice F x0 - ∏ i : Fin F.natDegree, (X - C (ρ i))).degree
            < (realSlice F x0).degree := by
              apply degree_sub_lt
              · rw [degree_eq_natDegree hq0monic.ne_zero, degree_eq_natDegree hpmonic.ne_zero,
                  hq0deg, hpdeg]
              · exact hq0monic.ne_zero
              · rw [hq0monic.leadingCoeff, hpmonic.leadingCoeff]
          _ = F.natDegree := by rw [degree_eq_natDegree hq0monic.ne_zero, hq0deg]
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hρroot i, eval_prod]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp
    have heval0 : ∀ t, (realSlice F x0).eval t = ∏ i, (t - ρ i) := by
      intro t; rw [hfac, eval_prod]; simp
    have hεex : ∃ ε : ℝ, 0 < ε ∧ ∀ i j : Fin F.natDegree, i ≠ j → 2 * ε < |ρ i - ρ j| := by
      have hT : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
        have hc2 : Continuous (fun ε : ℝ => 2 * ε) := continuous_const.mul continuous_id
        have := (hc2.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simpa using this
      have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j : Fin F.natDegree, i ≠ j → 2 * ε < |ρ i - ρ j| := by
        rw [Filter.eventually_all]; intro i
        rw [Filter.eventually_all]; intro j
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall (fun _ h => absurd hij h)
        · have hpos : 0 < |ρ i - ρ j| := abs_pos.mpr (sub_ne_zero.mpr (hρ.injective.ne hij))
          exact (hT.eventually (eventually_lt_nhds hpos)).mono (fun _ h _ => h)
      obtain ⟨ε, h1, h2⟩ := (hall.and self_mem_nhdsWithin).exists
      exact ⟨ε, h2, h1⟩
    obtain ⟨ε, hε, hεgap⟩ := hεex
    have hneg0 : ∀ j, (realSlice F x0).eval (ρ j - ε) * (realSlice F x0).eval (ρ j + ε) < 0 := by
      intro j
      rw [heval0, heval0, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      apply mul_neg_of_neg_of_pos
      · nlinarith
      · apply Finset.prod_pos
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hg := hεgap j i (Ne.symm hij)
        rcases lt_or_gt_of_ne (hρ.injective.ne hij) with h | h
        · rw [abs_of_pos (by linarith)] at hg
          apply mul_pos <;> linarith
        · rw [abs_of_neg (by linarith)] at hg
          apply mul_pos_of_neg_of_neg <;> linarith
    have hev : ∀ᶠ x in 𝓝 x0, ∀ j : Fin F.natDegree,
        (realSlice F x).eval (ρ j - ε) * (realSlice F x).eval (ρ j + ε) < 0 := by
      rw [Filter.eventually_all]; intro j
      have hc : Continuous (fun x =>
          (realSlice F x).eval (ρ j - ε) * (realSlice F x).eval (ρ j + ε)) :=
        (cont_slice F _).mul (cont_slice F _)
      exact hc.continuousAt.eventually (eventually_lt_nhds (hneg0 j))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have hsign := hball (show dist (r : ℝ) x0 < δ by rw [Real.dist_eq]; exact hr)
    have hdegr : (ratSlice F r).natDegree = F.natDegree := hF.natDegree_map _
    refine ⟨hdegr, ?_⟩
    unfold HasAllRealRoots
    rw [hdegr, ratSlice_map]
    have hroot : ∀ j : Fin F.natDegree, ∃ c ∈ Set.Ioo (ρ j - ε) (ρ j + ε),
        (realSlice F r).eval c = 0 := by
      intro j
      have hle : ρ j - ε ≤ ρ j + ε := by linarith
      have hcont : ContinuousOn (fun y => (realSlice F r).eval y) (Set.Icc (ρ j - ε) (ρ j + ε)) :=
        (Polynomial.continuous _).continuousOn
      have hs := hsign j
      by_cases ha : (realSlice F r).eval (ρ j - ε) < 0
      · have hb : 0 < (realSlice F r).eval (ρ j + ε) := by
          by_contra hb; push Not at hb; nlinarith
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hle hcont ⟨ha, hb⟩
        exact ⟨c, hc, hc0⟩
      · push Not at ha
        have ha' : 0 < (realSlice F r).eval (ρ j - ε) := by
          rcases ha.lt_or_eq with h | h
          · exact h
          · rw [← h] at hs; simp at hs
        have hb : (realSlice F r).eval (ρ j + ε) < 0 := by
          by_contra hb; push Not at hb; nlinarith
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hle hcont ⟨hb, ha'⟩
        exact ⟨c, hc, hc0⟩
    choose c hc hc0 using hroot
    refine ⟨c, ?_, hc0⟩
    intro i j hij
    have h1 := (hc i).2
    have h2 := (hc j).1
    have hg := hεgap i j (ne_of_lt hij)
    have hlt := hρ hij
    rw [abs_of_neg (by linarith)] at hg
    linarith
