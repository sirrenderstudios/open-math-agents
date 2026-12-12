-- Upstream: statements/mo-288876.lean (declaration OMA.S_mo_288876.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_288876
import Mathlib

namespace OMA.S_mo_288876

theorem sb_key {R : Type} [CommRing R] (n : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
      ∀ d < n + 1, p.coeff d = q.coeff d := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

theorem sb_ct {R : Type} [CommRing R] (n d : ℕ) (f : PowerSeries R) (h : d < n) :
    (PowerSeries.trunc n f).coeff d = PowerSeries.coeff d f := by
  rw [PowerSeries.coeff_trunc, if_pos h]

theorem sb_mul {R : Type} [CommRing R] (n : ℕ) (f g : PowerSeries R) :
    powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g := by
  unfold powerSeriesTrunc
  rw [← map_mul, sb_key]
  intro d hd
  rw [sb_ct _ _ _ hd, ← sb_ct (n + 1) d (f * g) hd, ← PowerSeries.trunc_trunc_mul_trunc, sb_ct _ _ _ hd,
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

theorem sb_rep {R : Type} [CommRing R] (n : ℕ) (x : K0Proj R n) :
    Ideal.Quotient.mk (truncIdeal R n) (Classical.choose (Ideal.Quotient.mk_surjective x)) = x :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

theorem sb_main :
    (∀ (R : Type) [CommRing R] (n : ℕ),
      Function.Surjective (truncMap R n) ∧
      Function.Surjective (powerSeriesTrunc R n) ∧
      powerSeriesTrunc R n 1 = 1 ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f + g) = powerSeriesTrunc R n f + powerSeriesTrunc R n g) ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g) ∧
      (∀ f : PowerSeries R,
        truncMap R n (powerSeriesTrunc R (n + 1) f) = powerSeriesTrunc R n f)) ∧
    (∀ (R : Type) [CommRing R] (c : ∀ n : ℕ, K0Proj R n),
      (∀ n : ℕ, truncMap R n (c (n + 1)) = c n) →
        ∃! f : PowerSeries R, ∀ n : ℕ, powerSeriesTrunc R n f = c n) ∧
    (∀ (R : Type) [CommRing R],
      ((1 - PowerSeries.X) * geomSeries R = 1) ∧
      ∀ n : ℕ,
        let t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
        (1 - t) * (∑ k ∈ Finset.range (n + 1), t ^ k) = 1 ∧
        powerSeriesTrunc R n (geomSeries R) = ∑ k ∈ Finset.range (n + 1), t ^ k) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) ∧
      geomSeries R ∉ Set.range (Polynomial.coeToPowerSeries.ringHom (R := R))) := by
  refine ⟨fun R _ n => ⟨?_, ?_, ?_, ?_, sb_mul n, ?_⟩, fun R _ c hc => ?_, fun R _ => ⟨?_, fun n => ?_⟩,
    fun R _ _ => ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨(p : PowerSeries R), ?_⟩
    unfold powerSeriesTrunc
    rw [sb_key]
    intro d hd
    rw [sb_ct _ _ _ hd, Polynomial.coeff_coe]
  · unfold powerSeriesTrunc
    rw [← map_one (Ideal.Quotient.mk (truncIdeal R n)), sb_key]
    intro d hd
    rw [sb_ct _ _ _ hd, Polynomial.coeff_one, PowerSeries.coeff_one]
  · intro f g
    unfold powerSeriesTrunc
    rw [← map_add, sb_key]
    intro d hd
    rw [sb_ct _ _ _ hd, Polynomial.coeff_add, sb_ct _ _ _ hd, sb_ct _ _ _ hd, map_add]
  · intro f
    unfold powerSeriesTrunc truncMap
    rw [Ideal.Quotient.factor_mk, sb_key]
    intro d hd
    rw [sb_ct _ _ _ hd, sb_ct _ _ _ (by omega)]
  · set r := fun n => Classical.choose (Ideal.Quotient.mk_surjective (c n)) with hr
    have hrc : ∀ n, Ideal.Quotient.mk (truncIdeal R n) (r n) = c n := fun n => sb_rep n (c n)
    have hstep : ∀ n, ∀ d < n + 1, (r (n + 1)).coeff d = (r n).coeff d := by
      intro n
      rw [← sb_key, hrc, ← hc, ← hrc (n + 1)]
      unfold truncMap
      rw [Ideal.Quotient.factor_mk]
    have hcoh : ∀ k d, (r (d + k)).coeff d = (r d).coeff d := by
      intro k d
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih, ← add_assoc, hstep _ _ (by omega)]
    refine ⟨PowerSeries.mk fun d => (r d).coeff d, fun n => ?_, fun g hg => ?_⟩
    · unfold powerSeriesTrunc
      rw [← hrc n, sb_key]
      intro d hd
      rw [sb_ct _ _ _ hd, PowerSeries.coeff_mk]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hd)
      exact (hcoh k d).symm
    · ext d
      have h := hg d
      unfold powerSeriesTrunc at h
      rw [← hrc d, sb_key] at h
      rw [PowerSeries.coeff_mk, ← h d (by omega), sb_ct _ _ _ (by omega)]
  · ext d
    rcases d with _ | d
    · simp [geomSeries, sub_mul]
    · simp [geomSeries, sub_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  · intro t
    refine ⟨?_, ?_⟩
    · rw [mul_neg_geom_sum, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
        (by unfold truncIdeal; exact Ideal.subset_span (Set.mem_singleton _)), sub_zero]
    · unfold powerSeriesTrunc
      simp only [t, ← map_pow, ← map_sum]
      rw [sb_key]
      intro d hd
      rw [sb_ct _ _ _ hd, Polynomial.finsetSum_coeff]
      simp [geomSeries, Polynomial.coeff_X_pow, Finset.mem_range, hd]
  · intro p q h
    exact Polynomial.coe_injective R h
  · rintro ⟨p, hp⟩
    have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    simp [geomSeries, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h

end OMA.S_mo_288876

theorem OMA.solution : type_of% @OMA.S_mo_288876.main := OMA.S_mo_288876.sb_main
