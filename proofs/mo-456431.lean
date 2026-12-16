-- Upstream: statements/mo-456431.lean (declaration OMA.S_mo_456431.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_456431
import Mathlib

open OMA.S_mo_456431

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  let A : Box := ⟨(0, 0, 0), 1, 2, 1, by norm_num, false⟩
  let B : Box := ⟨(0, 0, 0), 1, 2, 1, by norm_num, true⟩
  let C : Box := ⟨(0, 3, 0), 1, 1, 1, by norm_num, false⟩
  let D : Box := ⟨(0, 0, 0), 1, 1, 1, by norm_num, false⟩
  let E : Box := ⟨(2, 2, 2), 1, 1, 1, by norm_num, false⟩
  refine ⟨⟨A, B, C, ?_, ?_, ?_⟩, ⟨D, E, ?_, ?_⟩⟩
  · simp only [data, Prod.mk.injEq, true_and]
    refine ⟨rfl, ?_⟩
    funext v w
    simp only [squaredDist, vertex, A, B]
    split_ifs <;> simp <;> ring
  · rw [Set.disjoint_left]
    intro p hpB hpC
    simp only [surface, B, C] at hpB hpC
    simp at hpB hpC
    have h1 := hpB.2.1
    have h2 := hpC.2.1
    rw [abs_le] at h1 h2
    linarith [h1.2, h2.1]
  · -- the square {(x, 2, z) : |x| ≤ 1, |z| ≤ 1} lies in both surfaces
    let S : Set (ℝ × ℝ × ℝ) := {p | |p.1| ≤ 1 ∧ p.2.1 = 2 ∧ |p.2.2| ≤ 1}
    have hS : S ⊆ surface A ∩ surface C := by
      rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
      change |x| ≤ 1 at hx; change y = 2 at hy; change |z| ≤ 1 at hz
      subst hy
      simp only [surface, Set.mem_inter_iff, Set.mem_setOf_eq, A, C]
      norm_num [hx, hz]
    let π : ℝ × ℝ × ℝ → (Fin 2 → ℝ) := fun p => ![p.1, p.2.2]
    have hπ : LipschitzWith 1 π := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      simp only [NNReal.coe_one, one_mul]
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      fin_cases i
      · simp only [π, Fin.zero_eta, Matrix.cons_val_zero]
        exact le_of_le_of_eq (le_max_left _ _) Prod.dist_eq.symm
      · simp only [π, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact (le_of_le_of_eq (le_max_right _ _) Prod.dist_eq.symm).trans
          (le_of_le_of_eq (le_max_right _ _) Prod.dist_eq.symm)
    have hbox : Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1) ⊆ π '' S := by
      intro u hu
      refine ⟨(u 0, 2, u 1), ⟨?_, rfl, ?_⟩, ?_⟩
      · rw [abs_le]; exact ⟨hu.1 0, hu.2 0⟩
      · rw [abs_le]; exact ⟨hu.1 1, hu.2 1⟩
      · funext i; fin_cases i <;> rfl
    have hvol : (0 : ENNReal) < volume (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1)) := by
      rw [Real.volume_Icc_pi]
      simp
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) 2
    have h2 : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
      have := hausdorffMeasure_pi_real (ι := Fin 2)
      simpa using this
    have hle := hπ.hausdorffMeasure_image_le (d := 2) (by norm_num) S
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
    rw [h2] at hle
    calc (0 : ENNReal) < volume (Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ => 1)) := hvol
      _ ≤ volume (π '' S) := measure_mono hbox
      _ ≤ μH[2] S := hle
      _ ≤ μH[2] (surface A ∩ surface C) := measure_mono hS
  · refine ⟨(1, 1, 1), ?_, ?_⟩
    · simp only [surface, D]; norm_num
    · simp only [surface, E]; norm_num
  · have hns := MeasureTheory.Measure.nullSingletonClass_hausdorff (ℝ × ℝ × ℝ) (by norm_num : (0 : ℝ) < 2)
    apply nonpos_iff_eq_zero.mp
    calc μH[2] (surface D ∩ surface E) ≤ μH[2] ({(1, 1, 1)} : Set (ℝ × ℝ × ℝ)) := by
          apply measure_mono
          rintro ⟨x, y, z⟩ ⟨hD, hE⟩
          simp only [surface, D, E] at hD hE
          simp at hD hE
          obtain ⟨hx1, hy1, hz1, _⟩ := hD
          obtain ⟨hx2, hy2, hz2, _⟩ := hE
          rw [abs_le] at hx1 hy1 hz1 hx2 hy2 hz2
          have : x = 1 := by linarith [hx1.2, hx2.1]
          have : y = 1 := by linarith [hy1.2, hy2.1]
          have : z = 1 := by linarith [hz1.2, hz2.1]
          simp [*]
      _ = 0 := measure_singleton _
