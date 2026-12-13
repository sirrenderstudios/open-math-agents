import OMAStatements.S_mo_374779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374779.main := by
  simp only [OMA.S_mo_374779.Subnumerous, OMA.S_mo_374779.StrictlySubnumerous]
  refine ⟨fun α β => ⟨fun h => ?_, fun h => ?_⟩, fun α => ⟨⟨⟨fun a => {a}, Set.singleton_injective⟩⟩,
    ⟨fun e => Function.cantor_surjective e e.surjective⟩⟩,
    fun α h => h.2.false (Equiv.refl α), fun α β h1 h2 => ?_⟩
  · obtain ⟨⟨f⟩, ⟨g⟩⟩ := h
    exact Function.Embedding.antisymm f g
  · obtain ⟨e⟩ := h
    exact ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩
  · obtain ⟨⟨f⟩, he⟩ := h1
    obtain ⟨⟨g⟩, _⟩ := h2
    obtain ⟨e⟩ := Function.Embedding.antisymm f g
    exact he.false e
