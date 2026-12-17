-- Upstream: statements/mo-329857.lean (declaration OMA.S_mo_329857.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_329857
import Mathlib

open OMA.S_mo_329857

namespace OMA.H329857

lemma coeff_lin_mul {k : Type} [Field k] (i : Fin 2) (φ ψ : NodeSeries k) :
    MvPowerSeries.coeff (Finsupp.single i 1) (φ * ψ) =
      MvPowerSeries.coeff 0 φ * MvPowerSeries.coeff (Finsupp.single i 1) ψ +
      MvPowerSeries.coeff (Finsupp.single i 1) φ * MvPowerSeries.coeff 0 ψ := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

lemma coeff_X_lin {k : Type} [Field k] (i j : Fin 2) :
    MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X j : NodeSeries k) =
      if i = j then 1 else 0 := by
  rw [MvPowerSeries.coeff_X]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg, if_neg h]
    intro h'
    exact h ((Finsupp.single_left_inj one_ne_zero).mp h')

lemma coeff_rel_lin {k : Type} [Field k] (i : Fin 2) (u : NodeSeries k) :
    MvPowerSeries.coeff (Finsupp.single i 1)
      (u * (MvPowerSeries.X 0 * MvPowerSeries.X 1)) = 0 := by
  rw [coeff_lin_mul, coeff_lin_mul]
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff]

lemma not_principal (k : Type) [Field k] :
    ¬ Submodule.IsPrincipal ((origin k).map (Ideal.Quotient.mk (nodeRelation k))) := by
  rintro ⟨g', hg'⟩
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g'
  have hgJ : Ideal.Quotient.mk (nodeRelation k) g ∈
      (origin k).map (Ideal.Quotient.mk (nodeRelation k)) := by
    rw [hg']; exact Submodule.mem_span_singleton_self _
  have hg0 : MvPowerSeries.coeff 0 g = 0 := by
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hgJ
    obtain ⟨o, ho, hoe⟩ := hgJ
    rw [Ideal.Quotient.eq] at hoe
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hoe
    have h1 : MvPowerSeries.coeff 0 (o - g) = 0 := by
      rw [← hu, MvPowerSeries.coeff_zero_eq_constantCoeff]; simp
    have h2 : MvPowerSeries.constantCoeff o = 0 := ho
    rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h2] at h1
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    linear_combination -h1
  have key : ∀ j : Fin 2, ∃ h : NodeSeries k, ∀ i : Fin 2,
      (if i = j then (1 : k) else 0) = MvPowerSeries.coeff 0 h *
        MvPowerSeries.coeff (Finsupp.single i 1) g := by
    intro j
    have hX : Ideal.Quotient.mk (nodeRelation k) (MvPowerSeries.X j) ∈
        (origin k).map (Ideal.Quotient.mk (nodeRelation k)) := by
      apply Ideal.mem_map_of_mem
      show MvPowerSeries.constantCoeff _ = 0
      simp
    rw [hg'] at hX
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hX
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul, Ideal.Quotient.eq] at ha
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ha
    refine ⟨h, fun i => ?_⟩
    have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) hu
    rw [coeff_rel_lin, map_sub, coeff_lin_mul, coeff_X_lin, hg0, mul_zero, add_zero] at this
    linear_combination this
  obtain ⟨h, hh⟩ := key 0
  obtain ⟨h', hh'⟩ := key 1
  have a1 := hh 0
  have a2 := hh' 0
  have a3 := hh' 1
  simp at a1 a2 a3
  rcases a2 with h0 | h0
  · rw [h0] at a3; simp at a3
  · rw [h0] at a1; simp at a1

noncomputable def cc (k : Type) [Field k] : NodeSeries k →ₐ[k] k :=
  { (MvPowerSeries.constantCoeff : NodeSeries k →+* k) with
    commutes' := fun r => by rw [← MvPowerSeries.c_eq_algebraMap]; simp }

lemma cc_surj (k : Type) [Field k] : Function.Surjective (cc k) :=
  fun c => ⟨MvPowerSeries.C c, by simp [cc]⟩

lemma ker_cc (k : Type) [Field k] : RingHom.ker (cc k) = origin k := by
  ext x; simp [cc, origin, RingHom.mem_ker]

noncomputable def cluster1 (k : Type) [Field k] : FramedCluster k 1 where
  ideal := origin k
  relation_le := by
    rw [nodeRelation, Ideal.span_le, Set.singleton_subset_iff]
    show MvPowerSeries.constantCoeff _ = 0
    simp
  power_le := by rw [pow_one]
  le_origin := le_refl _
  frame := ((Ideal.quotientEquivAlgOfEq k (ker_cc k)).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective (cc_surj k))).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) k k).symm

end OMA.H329857

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_329857.main) := by
  intro hmain
  have hd := hmain (AlgebraicClosure ℚ) 1 (fun _ => 1) (fun _ => one_pos)
  have hempty : {z : FibreFrames (AlgebraicClosure ℚ) (fun _ : Fin 1 => 1) |
      locallyPrincipal z} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    have := hz 0
    have hI : (z 0).ideal = origin (AlgebraicClosure ℚ) :=
      le_antisymm (z 0).le_origin (by simpa using (z 0).power_le)
    rw [hI] at this
    exact OMA.H329857.not_principal _ this
  have hne : Nonempty (FibreFrames (AlgebraicClosure ℚ) (fun _ : Fin 1 => 1)) :=
    ⟨fun _ => OMA.H329857.cluster1 _⟩
  obtain ⟨z, hz⟩ := @Dense.nonempty _ (frameTopology (AlgebraicClosure ℚ) _) _ hne hd
  rw [hempty] at hz
  exact hz
