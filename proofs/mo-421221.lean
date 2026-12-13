import OMAStatements.S_mo_421221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421221.main := by
  intro γ δ
  constructor
  · rintro h ⟨κ, h1, h2⟩
    exact absurd (lt_of_lt_of_le (Cardinal.lt_ord.1 h1) (Cardinal.ord_le.1 h2)) (not_lt.2 h)
  · intro h
    by_contra hc
    exact h ⟨γ.card, Cardinal.lt_ord.2 (not_le.1 hc), Cardinal.ord_card_le γ⟩
