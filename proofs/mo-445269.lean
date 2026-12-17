-- Upstream: statements/mo-445269.lean (declaration OMA.S_mo_445269.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_445269
import Mathlib

open OMA.S_mo_445269

namespace OMA.H445269

theorem ins_mem {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin n → ℝ) (hy : y ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    i.insertNth t y ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨t1, t2⟩ := ht
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simpa [Fin.insertNth_apply_same] using by assumption
    · simp only [Fin.insertNth_apply_succAbove]
      first | exact h1 k | exact h2 k

end OMA.H445269

open BoxIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  intro E _ _ _ n C hCne hCcl hCcv f Df S Δ hS hcont hder hface hdiv
  classical
  by_contra hΔ
  obtain ⟨φ, u, hφC, hu⟩ := geometric_hahn_banach_closed_point hCcv hCcl hΔ
  let I : Box (Fin (n + 1)) := ⟨0, 1, fun _ => zero_lt_one⟩
  let Φ : (Fin (n + 1) → E) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i => φ.comp (ContinuousLinearMap.proj i)
  let F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x => Φ (f x)
  let c : ℝ := u / (n + 1)
  let F' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun x => if x ∈ S then c • ContinuousLinearMap.id ℝ _ else Φ.comp (Df x)
  have hInt := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I F F'
    (S ∩ Set.Icc 0 1) (hS.mono Set.inter_subset_left)
    (fun x hx => Φ.continuous.continuousAt.comp_continuousWithinAt (hcont x hx.2))
    (fun x hx => by
      have hxS : x ∉ S := fun h => hx.2 ⟨h, hx.1⟩
      have : F' x = Φ.comp (Df x) := if_neg hxS
      rw [this]
      exact Φ.hasFDerivAt.comp_hasFDerivWithinAt x (hder x ⟨hx.1, hxS⟩))
  have hg : ∀ x ∈ Box.Icc I, (∑ i, F' x (Pi.single i 1) i) ≤ u := by
    intro x hx
    by_cases hxS : x ∈ S
    · simp only [F', if_pos hxS]
      simp only [c]
      simp
      rw [mul_div_cancel₀ _ (by positivity)]
    · simp only [F', if_neg hxS, ContinuousLinearMap.comp_apply]
      have := hφC _ (hdiv x ⟨hx, hxS⟩)
      simpa [Φ, map_sum] using this.le
  have hface' : ∀ i : Fin (n + 1),
      integral (I.face i) IntegrationParams.GP (fun x => F (i.insertNth (I.upper i) x) i)
          BoxAdditiveMap.volume -
        integral (I.face i) IntegrationParams.GP (fun x => F (i.insertNth (I.lower i) x) i)
          BoxAdditiveMap.volume = φ (Δ i) := by
    intro i
    have hc1 : ContinuousOn (fun x => F (i.insertNth (I.upper i) x) i) (Box.Icc (I.face i)) := by
      have : ContinuousOn (fun x => f (i.insertNth (1 : ℝ) x)) (Set.Icc 0 1) :=
        hcont.comp (Continuous.continuousOn (by fun_prop))
          (fun y hy => OMA.H445269.ins_mem i 1 ⟨zero_le_one, le_rfl⟩ y hy)
      exact (((ContinuousLinearMap.proj i).comp Φ).continuous.comp_continuousOn this)
    have hc0 : ContinuousOn (fun x => F (i.insertNth (I.lower i) x) i) (Box.Icc (I.face i)) := by
      have : ContinuousOn (fun x => f (i.insertNth (0 : ℝ) x)) (Set.Icc 0 1) :=
        hcont.comp (Continuous.continuousOn (by fun_prop))
          (fun y hy => OMA.H445269.ins_mem i 0 ⟨le_rfl, zero_le_one⟩ y hy)
      exact (((ContinuousLinearMap.proj i).comp Φ).continuous.comp_continuousOn this)
    have i1 := integrable_of_continuousOn (l := IntegrationParams.GP) hc1 MeasureTheory.volume
    have i0 := integrable_of_continuousOn (l := IntegrationParams.GP) hc0 MeasureTheory.volume
    rw [BoxAdditiveMap.volume, ← integral_sub i1 i0]
    have heq : Set.EqOn ((fun x => F (i.insertNth (I.upper i) x) i) -
        (fun x => F (i.insertNth (I.lower i) x) i)) (fun _ => φ (Δ i)) (Box.Icc (I.face i)) := by
      intro y hy
      have := hface i y hy
      simp only [Pi.sub_apply, F, Φ, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      rw [← map_sub, ← this]
      rfl
    rw [((hasIntegral_congr _ _ heq (fun _ _ => rfl) _).mpr (hasIntegral_const _)).integral_eq]
    rw [← BoxAdditiveMap.volume, BoxAdditiveMap.volume_apply]
    simp [I, Box.face]
  have hval := hInt.integral_eq
  simp only [hface'] at hval
  rw [← map_sum] at hval
  have hsub := integral_sub (integrable_const (I := I) (l := IntegrationParams.GP)
    (vol := (BoxAdditiveMap.volume : _ →ᵇᵃ ℝ →L[ℝ] ℝ)) u) hInt.integrable
  have hconst : integral I IntegrationParams.GP (fun _ => u)
      (BoxAdditiveMap.volume : _ →ᵇᵃ ℝ →L[ℝ] ℝ) = u := by
    rw [integral_const, BoxAdditiveMap.volume_apply]
    simp [I]
  rw [hconst, hval] at hsub
  have hnn := integral_nonneg (I := I) (l := IntegrationParams.GP)
    (g := (fun _ => u) - fun x => ∑ i, F' x (Pi.single i 1) i)
    (fun x hx => by
      simp only [Pi.sub_apply]
      exact sub_nonneg.mpr (hg x hx)) MeasureTheory.volume
  rw [BoxAdditiveMap.volume] at hsub
  rw [hsub] at hnn
  linarith
