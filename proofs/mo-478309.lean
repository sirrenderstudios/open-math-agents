import OMAStatements.S_mo_478309

/-!
Both parts are tube-lemma arguments. The function
`phi (a', b, s) = dist (F (a', b, s)) (g a')` is continuous.

* Uniform smallness: `phi < eta` on the slice `s = 0` (where `phi = 0`), and this slice is
  `A x B` times a point; by compactness of `A x B` (generalized tube lemma
  `IsCompact.eventually_forall_of_forall_eventually`) there is a neighbourhood of `s = 0`
  on which `phi < eta` uniformly in `(a, b)`; pick `eps` inside it.
* Openness in `a`: if `phi < eta` for all `b` and `|s| <= r`, then in particular on the compact
  set `B x [-r/2, r/2]`, and the same tube lemma gives a neighbourhood of `a` on which
  `phi < eta` holds on all of `B x [-r/2, r/2]`.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_478309.main := by
  intro A B P _ _ _ _ _ F g hF hg h0 η hη
  constructor
  · have hK : IsCompact (Set.univ : Set (A × B)) := isCompact_univ
    have hφ : Continuous (fun p : ℝ × (A × B) => dist (F (p.2.1, p.2.2, p.1)) (g p.2.1)) := by
      fun_prop
    have key : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ (Set.univ : Set (A × B)),
        dist (F (y.1, y.2, s)) (g y.1) < η := by
      apply hK.eventually_forall_of_forall_eventually
      intro y _
      have hv : dist (F (y.1, y.2, (0:ℝ))) (g y.1) < η := by
        rw [h0, dist_self]; exact hη
      exact (hφ.tendsto ((0:ℝ), y)).eventually (gt_mem_nhds hv)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp key
    refine ⟨δ / 2, by positivity, fun a b s hs => ?_⟩
    have : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero]; linarith
    exact hδ' this (a, b) (Set.mem_univ _)
  · intro a r hr hab
    have hK : IsCompact (Set.univ ×ˢ Set.Icc (-(r/2)) (r/2) : Set (B × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    have hφ : Continuous (fun p : A × (B × ℝ) => dist (F (p.1, p.2.1, p.2.2)) (g p.1)) := by
      fun_prop
    have key : ∀ᶠ a' in 𝓝 a, ∀ y ∈ (Set.univ ×ˢ Set.Icc (-(r/2)) (r/2) : Set (B × ℝ)),
        dist (F (a', y.1, y.2)) (g a') < η := by
      apply hK.eventually_forall_of_forall_eventually
      intro y hy
      have hv : dist (F (a, y.1, y.2)) (g a) < η := by
        apply hab
        obtain ⟨_, h1, h2⟩ := hy
        rw [abs_le]; constructor <;> linarith
      exact (hφ.tendsto (a, y)).eventually (gt_mem_nhds hv)
    filter_upwards [key] with a' ha' b s hs
    apply ha' (b, s)
    refine ⟨Set.mem_univ _, ?_⟩
    rw [abs_le] at hs
    exact hs
