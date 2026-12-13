-- Upstream: statements/mo-248964.lean (declaration OMA.S_mo_248964.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_248964
import Mathlib

open OMA.S_mo_248964

theorem OMA.solution : type_of% @OMA.S_mo_248964.main := by
  intro G _
  have mem : ∀ x : G, x ∈ finiteResidual G ↔
      ∀ N : Subgroup G, N.Normal → Finite (G ⧸ N) → x ∈ N := by
    intro x; simp [finiteResidual, Subgroup.mem_iInf]
  have le : ∀ ψ : MulAut G, finiteResidual G ≤ (finiteResidual G).comap ψ.toMonoidHom := by
    intro ψ x hx
    rw [Subgroup.mem_comap, mem]
    intro N hN hF
    exact (mem x).1 hx (N.comap ψ.toMonoidHom) (hN.comap _) (by
      rw [← Subgroup.index_ne_zero_iff_finite,
        Subgroup.index_comap_of_surjective _ ψ.surjective, Subgroup.index_ne_zero_iff_finite]
      exact hF)
  have hc : ∀ φ : MulAut G, (finiteResidual G).comap φ.toMonoidHom = finiteResidual G := by
    intro φ
    refine le_antisymm ?_ (le φ)
    intro x hx
    simpa using le φ⁻¹ (Subgroup.mem_comap.mp hx)
  have hN : (finiteResidual G).Normal := ⟨fun n hn g => by
    rw [← hc (MulAut.conj g⁻¹), Subgroup.mem_comap]
    simpa [mul_assoc] using hn⟩
  refine ⟨hc, hN, ?_⟩
  · have := hN
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg : g ∉ finiteResidual G := fun h => hx ((QuotientGroup.eq_one_iff g).mpr h)
    rw [mem] at hg
    push Not at hg
    obtain ⟨N, hN, hF, hgN⟩ := hg
    have hle : finiteResidual G ≤ N := fun y hy => (mem y).1 hy N hN hF
    refine ⟨N.map (QuotientGroup.mk' _), hN.map _ (QuotientGroup.mk'_surjective _), ?_, ?_⟩
    · rw [← Subgroup.index_ne_zero_iff_finite,
        Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) (by rwa [QuotientGroup.ker_mk']),
        Subgroup.index_ne_zero_iff_finite]
      exact hF
    · rintro ⟨h, hh, he⟩
      apply hgN
      have h1 : h⁻¹ * g ∈ finiteResidual G := QuotientGroup.eq.mp (by simpa using he)
      simpa using N.mul_mem hh (hle h1)
