-- Upstream: statements/mo-479909.lean (declaration OMA.S_mo_479909.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_479909
import Mathlib

open OMA.S_mo_479909

open scoped ContDiff Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_479909.main := by
  intro γ hγ hper hγ'
  have hd : ContDiff ℝ ∞ (deriv γ) := by
    have := hγ.iterate_deriv 1
    simpa using this
  let g : ℝ × ℝ → Space := fun q => q.1 • deriv γ q.2
  have hg : ContDiff ℝ 1 g :=
    (contDiff_fst.smul (hd.comp contDiff_snd)).of_le (by exact_mod_cast le_top)
  have hdim : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ Space := by
    simp [Module.finrank_prod, Space]
  obtain ⟨v, hv⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  have hv' : ∀ a s, a • deriv γ s ≠ v := fun a s h => hv ⟨(a, s), h⟩
  let F : ℝ × ℝ → Space := fun q => γ q.1 + q.2 • v
  have hds : ∀ p, ds F p = deriv γ p.1 := by
    intro p
    show deriv (fun s => γ s + p.2 • v) p.1 = _
    exact deriv_add_const _
  have hdt : ∀ p, dt F p = v := by
    intro p
    show deriv (fun t => γ p.1 + t • v) p.2 = v
    have := ((hasDerivAt_id' p.2).smul_const v).const_add (γ p.1)
    simpa using this.deriv
  have hdsdt : ∀ p, ds (dt F) p = 0 := by
    intro p
    show deriv (fun s => dt F (s, p.2)) p.1 = 0
    simp [hdt]
  have hdtdt : ∀ p, dt (dt F) p = 0 := by
    intro p
    show deriv (fun t => dt F (p.1, t)) p.2 = 0
    simp [hdt]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact (hγ.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  · intro t s
    show γ (s + 1) + t • v = γ s + t • v
    rw [hper s]
  · intro s
    show γ s + (0 : ℝ) • v = γ s
    simp
  · intro p _
    constructor
    · show ds F p ⨯₃ dt F p ≠ 0
      rw [hds, hdt, crossProduct_ne_zero_iff_linearIndependent,
        LinearIndependent.pair_iff' (hγ' p.1)]
      exact fun a => hv' a p.1
    · unfold curvatureNumerator
      rw [hdtdt, hdsdt]
      simp
