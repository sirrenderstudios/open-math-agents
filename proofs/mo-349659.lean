-- Upstream: statements/mo-349659.lean (declaration OMA.S_mo_349659.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_349659
import Mathlib

open OMA.S_mo_349659

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨⟨⟨⊥, Set.mem_singleton _⟩, fun H K hKH hH => ?_, fun g H hH => ?_⟩,
    ⟨⟨⊥, ?_⟩, fun H K hKH hH => ?_, fun g H hH => ?_⟩, fun 𝒞 h𝒞 => ⟨?_, ?_, ?_⟩⟩
  · simp only [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact le_bot_iff.1 hKH
  · simp only [Set.mem_singleton_iff] at hH ⊢
    subst hH
    exact Subgroup.map_bot _
  · show Finite (⊥ : Subgroup G)
    infer_instance
  · have : Finite H := hH
    exact Finite.of_injective _ (Subgroup.inclusion_injective hKH)
  · have : Finite H := hH
    show Finite (H.map (conjHom g))
    refine Finite.of_surjective (fun x : H => (⟨conjHom g x, x, x.2, rfl⟩ : H.map (conjHom g))) ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · refine ⟨⊥, fun ℱ hℱ => ?_⟩
    obtain ⟨H, hH⟩ := (h𝒞 ℱ hℱ).1
    exact (h𝒞 ℱ hℱ).2.1 H ⊥ bot_le hH
  · exact fun H K hKH hH ℱ hℱ => (h𝒞 ℱ hℱ).2.1 H K hKH (hH ℱ hℱ)
  · exact fun g H hH ℱ hℱ => (h𝒞 ℱ hℱ).2.2 g H (hH ℱ hℱ)
