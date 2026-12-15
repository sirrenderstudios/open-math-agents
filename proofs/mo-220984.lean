import OMAStatements.S_mo_220984
import Mathlib

open CategoryTheory OMA.S_mo_220984

theorem OMA.solution : type_of% @OMA.S_mo_220984.main := by
  intro C _
  constructor
  · constructor
    · rintro ⟨S, hS1, hS2⟩
      choose f hfS hf using hS2
      refine ⟨fun q => f q.out, fun q => ?_⟩
      exact (Quotient.sound (s := isoSetoid C) (a := f q.out) (b := q.out)
        (show Nonempty (f q.out ≅ q.out) from ⟨(hf q.out).some.symm⟩)).trans (Quotient.out_eq q)
    · rintro ⟨s, hs⟩
      refine ⟨Set.range s, ?_, ?_⟩
      · rintro _ ⟨q1, rfl⟩ _ ⟨q2, rfl⟩ ⟨i⟩
        have : q1 = q2 := by
          rw [← hs q1, ← hs q2]
          exact Quotient.sound (s := isoSetoid C) (show Nonempty (s q1 ≅ s q2) from ⟨i⟩)
        rw [this]
      · intro X
        refine ⟨s (Quotient.mk (isoSetoid C) X), ⟨_, rfl⟩, ?_⟩
        have h' : Nonempty (s (Quotient.mk (isoSetoid C) X) ≅ X) := Quotient.exact (hs _)
        obtain ⟨i⟩ := h'
        exact ⟨i.symm⟩
  · intro S₁ S₂ h1 h2
    choose f hfS hf using h2.2
    let e : S₁ → S₂ := fun x => ⟨f x, hfS x⟩
    have bij : Function.Bijective e := by
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hxy' : f x = f y := congrArg Subtype.val hxy
        obtain ⟨i⟩ := hf x
        obtain ⟨j⟩ := hf y
        exact Subtype.ext (h1.1 x hx y hy ⟨i ≪≫ eqToIso hxy' ≪≫ j.symm⟩)
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx, ⟨i⟩⟩ := h1.2 y
        obtain ⟨j⟩ := hf x
        exact ⟨⟨x, hx⟩, Subtype.ext (h2.1 _ (hfS x) y hy ⟨j.symm ≪≫ i.symm⟩)⟩
    exact ⟨Equiv.ofBijective e bij, fun x => hf x⟩
