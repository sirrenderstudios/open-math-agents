-- Upstream: statements/mo-474497.lean (declaration OMA.S_mo_474497.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_474497
import Mathlib

open OMA.S_mo_474497

namespace OMA.S_mo_474497.Aux

theorem enough (K : Type) [Field K] [Finite K] :
    HasEnoughRootsOfUnity K (Nat.card Kˣ) := by
  have : NeZero (Nat.card Kˣ) := ⟨Nat.card_pos.ne'⟩
  apply HasEnoughRootsOfUnity.of_card_le
  let g : Kˣ → rootsOfUnity (Nat.card Kˣ) K := fun x =>
    ⟨x, by rw [mem_rootsOfUnity]; exact pow_card_eq_one'⟩
  exact Nat.card_le_card_of_injective g (fun a b h => by
    have := congrArg Subtype.val h
    exact this)

end OMA.S_mo_474497.Aux

theorem OMA.solution : type_of% @OMA.S_mo_474497.main := by
  intro K _ _ P _ G _ _ F
  constructor
  · intro hs
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
    classical
    have := Fintype.ofFinite P
    have hχ : ∀ p : P, ∃ χ : { χ : G →* Kˣ // @Continuous G Kˣ _ ⊥ χ },
        trace F χ = Pi.mulSingle p ζ := fun p => hs _
    choose χ hχ using hχ
    let π : G →* (P → Kˣ) := MonoidHom.pi (fun p => (χ p).val)
    have hπF : ∀ x, π (F x) = Pi.mulSingle x ζ := by
      intro x
      funext p
      have := congrFun (hχ p) x
      simp only [trace] at this
      simp only [π, MonoidHom.pi_apply, this]
      by_cases h : x = p
      · subst h; simp
      · rw [Pi.mulSingle_eq_of_ne (Ne.symm h), Pi.mulSingle_eq_of_ne h]
    have hcl : Subgroup.closure (Set.range (π ∘ F)) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [← Finset.univ_prod_mulSingle f]
      refine Subgroup.prod_mem _ (fun x _ => ?_)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ (f x))
      rw [← hk]
      have : Pi.mulSingle x (ζ ^ k) = (Pi.mulSingle x ζ : P → Kˣ) ^ k :=
        map_zpow (MonoidHom.mulSingle (fun _ : P => Kˣ) x) ζ k
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (show Pi.mulSingle x ζ ∈ Set.range (π ∘ F) from ⟨x, hπF x⟩)) k
    refine ⟨P → Kˣ, inferInstance, inferInstance, ?_, ?_, π, ?_, ?_, hcl⟩
    · rw [Nat.card_fun]
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro f
      funext x
      simp [pow_card_eq_one']
    · letI tQ : TopologicalSpace (P → Kˣ) := ⊥
      letI tK : TopologicalSpace Kˣ := ⊥
      have : DiscreteTopology (P → Kˣ) := ⟨rfl⟩
      have : DiscreteTopology Kˣ := ⟨rfl⟩
      show Continuous π
      rw [continuous_discrete_rng]
      intro b
      have : π ⁻¹' {b} = ⋂ p, (χ p).val ⁻¹' {b p} := by
        ext g
        simp [π, funext_iff]
      rw [this]
      apply isOpen_iInter_of_finite
      intro p
      exact continuous_discrete_rng.mp (χ p).2 (b p)
    · intro f
      have hm : f ∈ (π.range) := by
        rw [MonoidHom.range_eq_top.mpr ?_]
        · trivial
        · rw [← MonoidHom.range_eq_top]
          rw [eq_top_iff, ← hcl, Subgroup.closure_le]
          rintro _ ⟨x, rfl⟩
          exact ⟨F x, rfl⟩
      exact hm
  · rintro ⟨Q, grp, hfin, hcard, hexp, π, hcont, hsurj, hcl⟩
    have : HasEnoughRootsOfUnity K (Nat.card Kˣ) := OMA.S_mo_474497.Aux.enough K
    have : NeZero (Nat.card Kˣ) := ⟨Nat.card_pos.ne'⟩
    have : HasEnoughRootsOfUnity K (Monoid.exponent Q) := HasEnoughRootsOfUnity.of_dvd K hexp
    let Φ : (Q →* Kˣ) → (P → Kˣ) := fun ψ x => ψ (π (F x))
    have hinj : Function.Injective Φ := by
      intro ψ₁ ψ₂ h
      apply MonoidHom.eq_of_eqOn_dense hcl
      rintro _ ⟨x, rfl⟩
      exact congrFun h x
    have hbij : Function.Bijective Φ := by
      apply hinj.bijective_of_nat_card_le
      rw [Nat.card_fun, ← hcard, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    intro f
    obtain ⟨ψ, hψ⟩ := hbij.2 f
    refine ⟨⟨ψ.comp π, ?_⟩, ?_⟩
    · letI tQ : TopologicalSpace Q := ⊥
      letI tK : TopologicalSpace Kˣ := ⊥
      have : DiscreteTopology Q := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := ψ)).comp hcont
    · rw [← hψ]
      rfl
