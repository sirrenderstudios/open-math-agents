-- Upstream: statements/mo-383063.lean (declaration OMA.S_mo_383063.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_383063
import Mathlib

open OMA.S_mo_383063

open Set Topology Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383063.main) := by
  intro h
  have hseg : ∀ a b : ℝ, dimH ((fun x : ℝ => (x + a, b)) '' Icc (0 : ℝ) 1) = 1 := by
    intro a b
    have hiso : Isometry (fun x : ℝ => (x + a, b)) := by
      refine Isometry.of_dist_eq fun x y => ?_
      simp [Prod.dist_eq]
    rw [hiso.dimH_image, Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hcount : (levels).Countable := (countable_range _).insert 0
  have : Countable ↥levels := hcount.to_subtype
  have h0 : (0 : ℝ) ∈ levels := mem_insert _ _
  let f : unitInterval × ↥levels → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
  have hf : IsEmbedding f :=
    IsEmbedding.prodMap IsEmbedding.subtypeVal IsEmbedding.subtypeVal
  have hfr : range f = ⋃ t : ↥levels, (fun x : ℝ => (x + 0, (t : ℝ))) '' Icc (0 : ℝ) 1 := by
    ext ⟨u, v⟩
    simp only [mem_range, mem_iUnion, mem_image, Prod.mk.injEq, add_zero, f]
    constructor
    · rintro ⟨⟨x, t⟩, h1, h2⟩
      exact ⟨t, x, x.2, h1, h2⟩
    · rintro ⟨t, x, hx, h1, h2⟩
      exact ⟨(⟨x, hx⟩, t), h1, h2⟩
  have hfd : dimH (range f) = 1 := by
    rw [hfr, dimH_iUnion]
    simp only [hseg]
    have : Nonempty ↥levels := ⟨⟨0, h0⟩⟩
    exact ciSup_const
  let s : ↥levels → ℝ := fun t => if (t : ℝ) = 0 then 0 else 1
  let g : ↥levels → unitInterval → ℝ × ℝ := fun t x => ((x : ℝ) + s t, 0)
  have hgiso : ∀ t, Isometry (g t) := by
    intro t
    refine Isometry.of_dist_eq fun x y => ?_
    simp [g, Prod.dist_eq, Subtype.dist_eq]
  have hgr : ∀ t, range (g t) = (fun x : ℝ => (x + s t, 0)) '' Icc (0 : ℝ) 1 := by
    intro t
    ext ⟨u, v⟩
    simp only [mem_range, mem_image, g]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, x.2, hx⟩
    · rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx⟩, h⟩
  obtain ⟨G, hG, hGg⟩ := h unitInterval f hf hfd g (fun t => (hgiso t).isEmbedding)
    (fun t => by rw [hgr t]; exact hseg _ _)
  let tn : ℕ → ↥levels := fun n => ⟨1 / ((n : ℝ) + 1), mem_insert_of_mem _ ⟨n, rfl⟩⟩
  have htn : Tendsto tn atTop (𝓝 ⟨0, h0⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => G ((0 : unitInterval), tn n)) atTop
      (𝓝 (G ((0 : unitInterval), ⟨0, h0⟩))) :=
    (hG.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds htn)
  have hval : ∀ n, G ((0 : unitInterval), tn n) = (1, 0) := by
    intro n
    rw [hGg]
    have : ((tn n : ℝ)) ≠ 0 := by
      show 1 / ((n : ℝ) + 1) ≠ 0
      positivity
    simp [g, s, this]
  have hval0 : G ((0 : unitInterval), ⟨0, h0⟩) = (0, 0) := by
    rw [hGg]; simp [g, s]
  simp only [hval, hval0] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  simp at this
