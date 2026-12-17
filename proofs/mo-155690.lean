-- Upstream: statements/mo-155690.lean (declaration OMA.S_mo_155690.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_155690
import Mathlib

open OMA.S_mo_155690

namespace OMA.S_mo_155690.Aux

theorem retr {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (X : Obj) (a : F.val X) :
    F.map (S.i0 X) (F.map (S.proj X) a) = a := by
  rw [← F.map_comp, S.proj_i0, F.map_id]

theorem retr1 {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S) (X : Obj) (a : F.val X) :
    F.map (S.i1 X) (F.map (S.proj X) a) = a := by
  rw [← F.map_comp, S.proj_i1, F.map_id]

theorem part1 : Part1A1Invariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro Obj S F
    refine ⟨⟨fun h X => ⟨retr S F X, fun b => ?_⟩, fun h X => ⟨fun a b hab => ?_, fun b => ?_⟩⟩,
      fun h => ⟨fun X b => ?_, fun {X Y} f g hfg a => ?_⟩⟩
    · obtain ⟨a, rfl⟩ := (h X).2 b
      rw [retr]
    · rw [← retr S F X a, hab, retr]
    · exact ⟨F.map (S.i0 X) b, (h X).2 b⟩
    · obtain ⟨a, rfl⟩ := (h X).2 b
      rw [retr, retr1]
    · obtain ⟨H, rfl, rfl⟩ := hfg
      rw [F.map_comp, F.map_comp]
      obtain ⟨c, hc⟩ := (h X).2 (F.map H a)
      rw [← hc, retr, retr1]
  · intro Obj S F hP X
    obtain ⟨s, hs1, hs2⟩ := hP X
    refine ⟨fun a b hab => ?_, fun b => ⟨F.map s b, ?_⟩⟩
    · have h1 : ∀ c, F.map s (F.map (S.proj X) c) = c := fun c => by
        rw [← F.map_comp, hs1, F.map_id]
      rw [← h1 a, hab, h1]
    · rw [← F.map_comp, hs2, F.map_id]
  · refine ⟨?_, fun p q h => Int.eq_one_or_neg_one_of_mul_eq_one h, fun p q => rfl⟩
    rintro ⟨c, hc⟩
    have := congrFun hc 1
    simp [constPoly, polyT] at this

theorem part2 : Part2PointedVsUnpointed := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨S3.r, rfl⟩⟩
  · intro X Y
    refine ⟨⟨fun φ x => φ.toFun (some x), fun g => ⟨fun o => Option.elim o Y.pt g, rfl⟩, ?_, ?_⟩⟩
    · intro φ
      obtain ⟨f, hf⟩ := φ
      congr 1
      funext o
      cases o with
      | none => exact hf.symm
      | some x => rfl
    · intro g; rfl
  · intro X
    refine ⟨⟨⟨fun _ => X.pt, rfl⟩, ?_⟩, ⟨⟨fun _ => (), rfl⟩, ?_⟩⟩
    · intro g
      obtain ⟨f, hf⟩ := g
      congr 1
      funext u
      exact hf
    · intro g
      obtain ⟨f, hf⟩ := g
      congr 1
  · rintro ⟨f⟩
    exact (f ()).elim
  · intro X
    refine ⟨⟨Quot.lift (fun p : Option Unit × X.Carrier => Option.elim p.1 X.pt (fun _ => p.2)) ?_,
      fun x => Quot.mk _ (some (), x), ?_, ?_⟩⟩
    · rintro ⟨o1, x1⟩ ⟨o2, x2⟩ h
      rcases h with h | ⟨h1, h2⟩
      · rw [h]
      · have e1 : Option.elim o1 X.pt (fun _ => x1) = X.pt := by
          rcases h1 with h1 | h1
          · change o1 = none at h1
            subst h1; rfl
          · change x1 = X.pt at h1
            cases o1 <;> simp [h1]
        have e2 : Option.elim o2 X.pt (fun _ => x2) = X.pt := by
          rcases h2 with h2 | h2
          · change o2 = none at h2
            subst h2; rfl
          · change x2 = X.pt at h2
            cases o2 <;> simp [h2]
        exact e1.trans e2.symm
    · intro q
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨o, x⟩ := p
        cases o with
        | none =>
          apply Quot.sound
          exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
        | some u => cases u; rfl
    · intro x; rfl
  · intro X Y
    refine ⟨⟨fun o => Option.elim o (Quot.mk _ (none, none)) (fun p => Quot.mk _ (some p.1, some p.2)),
      Quot.lift (fun p : Option X × Option Y => Option.elim p.1 none
        (fun x => Option.elim p.2 none (fun y => some (x, y)))) ?_, ?_, ?_⟩⟩
    · rintro ⟨o1, x1⟩ ⟨o2, x2⟩ h
      rcases h with h | ⟨h1, h2⟩
      · rw [h]
      · have e1 : Option.elim o1 none (fun x => Option.elim x1 none (fun y => some (x, y))) =
            (none : Option (X × Y)) := by
          rcases h1 with h1 | h1
          · change o1 = none at h1
            subst h1; rfl
          · change x1 = none at h1
            subst h1; cases o1 <;> rfl
        have e2 : Option.elim o2 none (fun x => Option.elim x2 none (fun y => some (x, y))) =
            (none : Option (X × Y)) := by
          rcases h2 with h2 | h2
          · change o2 = none at h2
            subst h2; rfl
          · change x2 = none at h2
            subst h2; cases o2 <;> rfl
        exact e1.trans e2.symm
    · intro o
      cases o with
      | none => rfl
      | some p => rfl
    · intro q
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨o1, o2⟩ := p
        cases o1 with
        | none =>
          apply Quot.sound
          exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
        | some x =>
          cases o2 with
          | none =>
            apply Quot.sound
            exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
          | some y => rfl
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro a
    cases a <;> rfl
  · intro h
    cases h

end OMA.S_mo_155690.Aux

theorem OMA.solution : type_of% @OMA.S_mo_155690.main :=
  ⟨OMA.S_mo_155690.Aux.part1, OMA.S_mo_155690.Aux.part2⟩
