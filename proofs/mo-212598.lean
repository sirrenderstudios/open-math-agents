-- Upstream: statements/mo-212598.lean (declaration OMA.S_mo_212598.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_212598
import Mathlib

open OMA.S_mo_212598
open Set

namespace OMA.S_mo_212598.Aux

noncomputable def pt (c : ℝ) : Euc 1 := EuclideanSpace.single 0 c

theorem pt_apply (c : ℝ) : (pt c) 0 = c := by simp [pt]

theorem norm_pt (c : ℝ) : ‖pt c‖ = |c| := by simp [pt, PiLp.norm_single]

theorem abs_coord (v : Euc 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

end OMA.S_mo_212598.Aux

open OMA.S_mo_212598.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212598.main) := by
  intro h
  let plus : Sphere 0 := ⟨pt 1, by simp [norm_pt]⟩
  let minus : Sphere 0 := ⟨pt (-1), by simp [norm_pt]⟩
  let B := Euc 1
  let E := B × Sphere 0
  let A : Set B := {0, pt 2}
  have h02 : (0 : B) ≠ pt 2 := by
    intro h0
    have := congrArg (fun v : Euc 1 => v 0) h0
    simp [pt_apply] at this
  let a : C(A, E) := ⟨fun x => (x.1, if x.1 = 0 then plus else minus),
    continuous_of_discreteTopology⟩
  have hpair : ManifoldPair A ∨ CWPair A := by
    left
    refine ⟨inferInstance, inferInstance, 1, 0, ⟨chartedSpaceSelf _⟩, ?_⟩
    intro x hx
    refine ⟨OpenPartialHomeomorph.ofSet (Metric.ball x 1) Metric.isOpen_ball,
      affineSpan ℝ {x}, Metric.mem_ball_self one_pos, ?_, ?_⟩
    · rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
    · intro y hy
      simp only [OpenPartialHomeomorph.ofSet_apply, id, AffineSubspace.mem_affineSpan_singleton]
      have hy' : dist y x < 1 := hy
      constructor
      · intro hyA
        by_contra hne
        have hd : dist (0 : B) (pt 2) = 2 := by
          rw [dist_comm, dist_eq_norm, sub_zero, norm_pt]; norm_num
        rcases hx with rfl | rfl <;> rcases hyA with rfl | rfl
        · exact hne rfl
        · rw [dist_comm] at hy'; linarith
        · linarith
        · exact hne rfl
      · rintro rfl; exact hx
  have htriv : ∀ b : B, ∃ t : Bundle.Trivialization (Sphere 0) (Prod.fst : E → B), b ∈ t.baseSet := by
    intro b
    refine ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl E).toOpenPartialHomeomorph
              baseSet := univ
              open_baseSet := isOpen_univ
              source_eq := by simp
              target_eq := by simp
              proj_toFun := fun _ _ => rfl }, mem_univ _⟩
  have hpa : ∀ x : A, Prod.fst (a x) = x := fun x => rfl
  obtain ⟨φ⟩ := h 0 B E A Prod.fst a plus hpair htriv hpa
  let g : BasedMaps A plus := ⟨ContinuousMap.const _ plus, rfl⟩
  obtain ⟨s, hsp, hsa⟩ := φ.symm g
  let f : B → ℝ := fun b => ((s b).2 : Euc 1) 0
  have hf : Continuous f := by
    have : Continuous fun b => ((s b).2 : Euc 1) :=
      continuous_subtype_val.comp (continuous_snd.comp s.continuous)
    exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp this
  have f0 : f 0 = 1 := by
    have := hsa ⟨0, Or.inl rfl⟩
    simp only [f]
    rw [this]
    simp [a, plus, pt_apply]
  have f2 : f (pt 2) = -1 := by
    have := hsa ⟨pt 2, Or.inr rfl⟩
    simp only [f]
    rw [this]
    simp [a, minus, pt_apply, Ne.symm h02]
  have habs : ∀ b, |f b| = 1 := by
    intro b
    rw [← abs_coord]
    exact mem_sphere_zero_iff_norm.mp (s b).2.2
  have : (0 : ℝ) ∈ Icc (f (pt 2)) (f 0) := by rw [f0, f2]; constructor <;> norm_num
  obtain ⟨b, hb⟩ := intermediate_value_univ (pt 2) 0 hf this
  have := habs b
  rw [hb] at this
  norm_num at this
