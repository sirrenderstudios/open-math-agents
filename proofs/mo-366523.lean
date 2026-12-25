import OMAStatements.S_mo_366523

private lemma cofinite_secondCountable : SecondCountableTopology (CofiniteTopology ℕ) := by
  refine ⟨⟨{U : Set (CofiniteTopology ℕ) | IsOpen U}, ?_, ?_⟩⟩
  · have hsub : {U : Set (CofiniteTopology ℕ) | IsOpen U} ⊆
        insert ∅ ((fun s : Finset (CofiniteTopology ℕ) => (s : Set (CofiniteTopology ℕ))ᶜ) '' Set.univ) := by
      intro U hU
      rcases U.eq_empty_or_nonempty with rfl | hne
      · exact Set.mem_insert _ _
      · right
        have hfin : (Uᶜ).Finite := (CofiniteTopology.isOpen_iff.mp hU) hne
        refine ⟨hfin.toFinset, Set.mem_univ _, ?_⟩
        ext x
        simp
    have : Countable (CofiniteTopology ℕ) := CofiniteTopology.of.countable_iff.mp inferInstance
    exact ((Set.countable_univ.image _).insert ∅).mono hsub
  · exact TopologicalSpace.isTopologicalBasis_opens.eq_generateFrom

private lemma cofinite_compact : CompactSpace (CofiniteTopology ℕ) := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  let x0 : CofiniteTopology ℕ := CofiniteTopology.of (0 : ℕ)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x0 ∈ U i := by
    have : x0 ∈ ⋃ i, U i := hUcov (Set.mem_univ x0)
    simpa using this
  have hne : (U i₀).Nonempty := ⟨x0, hi₀⟩
  have hfin : ((U i₀)ᶜ).Finite := (CofiniteTopology.isOpen_iff.mp (hUo i₀)) hne
  have hpick : ∀ x : CofiniteTopology ℕ, ∃ i, x ∈ U i := by
    intro x
    have : x ∈ ⋃ i, U i := hUcov (Set.mem_univ x)
    simpa using this
  choose f hf using hpick
  classical
  refine ⟨insert i₀ (hfin.toFinset.image f), ?_⟩
  intro x _
  by_cases hx : x ∈ U i₀
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
  · refine Set.mem_iUnion₂.mpr ⟨f x, Finset.mem_insert_of_mem ?_, hf x⟩
    exact Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hx)

private lemma cofinite_connected : ConnectedSpace (CofiniteTopology ℕ) := by
  have : Nonempty (CofiniteTopology ℕ) := ⟨CofiniteTopology.of (0 : ℕ)⟩
  have : Infinite (CofiniteTopology ℕ) := CofiniteTopology.of.infinite_iff.mp inferInstance
  have : PreconnectedSpace (CofiniteTopology ℕ) := by
    refine ⟨?_⟩
    intro U V hU hV _ hUne hVne
    have hUne' : U.Nonempty := by simpa using hUne
    have hVne' : V.Nonempty := by simpa using hVne
    have hUfin : (Uᶜ).Finite := (CofiniteTopology.isOpen_iff.mp hU) hUne'
    have hVfin : (Vᶜ).Finite := (CofiniteTopology.isOpen_iff.mp hV) hVne'
    have hfin : ((U ∩ V)ᶜ).Finite := by
      rw [Set.compl_inter]
      exact hUfin.union hVfin
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    exact ⟨x, Set.mem_univ x, by simpa using hx.2⟩
  exact ⟨inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  have : SecondCountableTopology (CofiniteTopology ℕ) := cofinite_secondCountable
  have : CompactSpace (CofiniteTopology ℕ) := cofinite_compact
  have : ConnectedSpace (CofiniteTopology ℕ) := cofinite_connected
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩⟩
