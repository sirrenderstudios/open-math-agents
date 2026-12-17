-- Upstream: statements/mo-176680.lean (declaration OMA.S_mo_176680.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_176680
import Mathlib

open OMA.S_mo_176680

theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  have h1 : properCliqueColourings n x = Finset.univ.filter (fun c : Fin n → Fin x => Function.Injective c) := by
    unfold properCliqueColourings
    apply Finset.filter_congr
    intro c _
    exact ⟨fun h i j hij => by_contra fun hne => h i j hne hij, fun h i j hne hc => hne (h hc)⟩
  rw [h1, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
