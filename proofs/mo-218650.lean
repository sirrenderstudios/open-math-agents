-- Upstream: statements/mo-218650.lean (declaration OMA.S_mo_218650.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_218650
import Mathlib

open OMA.S_mo_218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main := by
  have hfin : ∀ r m : ℕ, Finite (DehnPres r m) := by
    intro r m
    let S : Set (Word r × Word r) := {p | p.1.length ≤ m ∧ p.2.length ≤ m}
    have hS : S.Finite :=
      ((List.finite_length_le (Sym r) m).prod (List.finite_length_le (Sym r) m)).subset
        (fun p hp => ⟨hp.1, hp.2⟩)
    have := hS.finite_subsets.to_subtype
    refine Finite.of_injective (β := {s : Set (Word r × Word r) | s ⊆ S})
      (fun P => ⟨(P.rules : Set _), fun p hp => ?_⟩) ?_
    · have := P.valid p hp; exact ⟨by omega, by omega⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have h' := congrArg Subtype.val h
      simp only [Finset.coe_inj] at h'
      subst h'; rfl
  refine ⟨fun r m => ⟨hfin r m, fun δ => ?_⟩, ?_⟩
  · have := hfin r m
    obtain ⟨B, hB⟩ := (Set.finite_range δ).bddAbove
    exact ⟨B, fun P => hB ⟨P, rfl⟩⟩
  · intro r m P k w₁ w₂ h
    induction h with
    | refl w => simp
    | step hs _ ih =>
      obtain ⟨pre, suf, rule, hr, rfl, rfl⟩ := hs
      have := (P.valid rule hr).1
      simp only [List.length_append] at ih ⊢
      omega
