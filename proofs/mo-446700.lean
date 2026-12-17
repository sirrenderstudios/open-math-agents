-- Upstream: statements/mo-446700.lean (declaration OMA.S_mo_446700.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_446700
import Mathlib

open OMA.S_mo_446700

namespace OMA.H_mo_446700

open unitInterval

theorem ivt (γ : I → ℝ) (hγ : Continuous γ) (a b : I) (ha : γ a < 0) (hb : 0 < γ b) :
    ∃ t, γ t = 0 := by
  have h := intermediate_value_univ a b hγ
  exact h ⟨ha.le, hb.le⟩

noncomputable def phi : ℝˣ ⧸ (⊥ : Subgroup ℝˣ) → ℝ := fun q =>
  Quotient.liftOn' q (fun x : ℝˣ => (x : ℝ)) (fun a b h => by
    have h2 : a⁻¹ * b ∈ (⊥ : Subgroup ℝˣ) := QuotientGroup.leftRel_apply.mp h
    rw [Subgroup.mem_bot, inv_mul_eq_one] at h2
    rw [h2])

theorem phi_mk (x : ℝˣ) : phi (QuotientGroup.mk x) = (x : ℝ) := rfl

theorem phi_cont : Continuous phi := by
  apply Continuous.quotient_liftOn'
  exact Units.continuous_val

theorem phi_ne (q : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) : phi q ≠ 0 := by
  induction q using QuotientGroup.induction_on with
  | H x => rw [phi_mk]; exact x.ne_zero

end OMA.H_mo_446700

open OMA.H_mo_446700 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446700.main) := by
  intro h
  have hcl : IsClosed (((⊥ : Subgroup ℝˣ)) : Set ℝˣ) := by
    rw [Subgroup.coe_bot]; exact isClosed_singleton
  obtain ⟨g, hg, f, hf1, ⟨F⟩⟩ := h ℝ ℝˣ ⊥ hcl (ZerothHomotopy.mk (-1))
  have hj : Joined g (-1) := Quotient.exact hg
  obtain ⟨p⟩ := hj
  have hgneg : (g : ℝ) < 0 := by
    by_contra hpos
    push Not at hpos
    have hpos' : 0 < (g : ℝ) := lt_of_le_of_ne hpos (Ne.symm g.ne_zero)
    obtain ⟨t, ht⟩ := ivt (fun t => ((p t : ℝˣ) : ℝ)) (Units.continuous_val.comp p.continuous)
      1 0 (by simp) (by simpa using hpos')
    exact (p t).ne_zero ht
  have h0 : phi (F (0, QuotientGroup.mk 1)) < 0 := by
    simp only [ContinuousMap.Homotopy.apply_zero]
    change ((g * 1 : ℝˣ) : ℝ) < 0
    simpa using hgneg
  have h1 : 0 < phi (F (1, QuotientGroup.mk 1)) := by
    simp only [ContinuousMap.Homotopy.apply_one]
    rw [hf1, phi_mk]
    simp
  obtain ⟨t, ht⟩ := ivt (fun t => phi (F (t, QuotientGroup.mk 1)))
    (phi_cont.comp (F.continuous.comp (Continuous.prodMk continuous_id continuous_const)))
    0 1 h0 h1
  exact phi_ne _ ht
