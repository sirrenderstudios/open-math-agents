-- Upstream: statements/mo-495984.lean (declaration OMA.S_mo_495984.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_495984
import Mathlib

open OMA.S_mo_495984

theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  have refl : ∀ A, wadgeLE A A := fun A => ⟨id, continuous_id, rfl⟩
  have trans : ∀ A B C, wadgeLE A B → wadgeLE B C → wadgeLE A C := by
    rintro A B C ⟨f, hf, h1⟩ ⟨g, hg, h2⟩
    exact ⟨g ∘ f, hg.comp hf, by subst h1 h2; rfl⟩
  have hEq : Equivalence wadgeEquiv :=
    ⟨fun A => ⟨refl A, refl A⟩, fun h => ⟨h.2, h.1⟩, fun h1 h2 => ⟨trans _ _ _ h1.1 h2.1, trans _ _ _ h2.2 h1.2⟩⟩
  have key : ∀ A A', Quot.mk wadgeEquiv A = Quot.mk wadgeEquiv A' → wadgeEquiv A A' :=
    fun A A' h => hEq.eqvGen_iff.mp (Quot.eqvGen_exact h)
  refine ⟨fun A B => ⟨?_, ?_⟩, fun x y => ∃ A B, x = Quot.mk wadgeEquiv A ∧ y = Quot.mk wadgeEquiv B ∧ wadgeLE A B,
    fun A B => ⟨?_, fun h => ⟨A, B, rfl, rfl, h⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, by rw [h, Set.preimage_compl]⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, by rw [← compl_compl A, h, Set.preimage_compl, compl_compl]⟩
  · rintro ⟨A', B', hA, hB, h⟩
    exact trans _ _ _ (key _ _ hA).1 (trans _ _ _ h (key _ _ hB).2)
  · intro x
    induction x using Quot.ind with
    | mk A => exact ⟨A, A, rfl, rfl, refl A⟩
  · rintro x y z ⟨A, B, rfl, rfl, h1⟩ ⟨B', C, hB, rfl, h2⟩
    exact ⟨A, C, rfl, rfl, trans _ _ _ h1 (trans _ _ _ (key _ _ hB).1 h2)⟩
  · rintro x y ⟨A, B, rfl, rfl, h1⟩ ⟨B', A', hB, hA, h2⟩
    exact Quot.sound ⟨h1, trans _ _ _ (key _ _ hB).1 (trans _ _ _ h2 (key _ _ hA).2)⟩
