import OMAStatements.S_mo_495083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495083.main := by
  intro V W _ _ _ _ G H _ _ φ
  have hd : ∀ v : V, H.degree (φ v) = G.degree v := fun v => φ.degree_eq v
  refine ⟨hd, fun d => ⟨fun h w => ?_, fun h v => ?_⟩, (φ.card_edgeFinset_eq).symm, ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [hd]; exact h v
  · rw [← hd]; exact h (φ v)
  · rw [← Finset.map_univ_equiv φ.toEquiv, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ => hd v
