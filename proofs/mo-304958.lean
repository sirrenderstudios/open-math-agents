-- Upstream: statements/mo-304958.lean (declaration OMA.S_mo_304958.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_304958
import Mathlib

namespace OMA.S_mo_304958

variable {D : Type*} [HeytingAlgebra D]

theorem part1 (b a : D) (_ : b ≤ a) : IsMonad (polyFunctor b a) ↔ a = ⊤ := by
  constructor
  · rintro ⟨_, h2, _⟩
    exact top_le_iff.1 (le_trans (h2 ⊤) inf_le_left)
  · rintro rfl
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
    · simp only [polyFunctor, top_inf_eq]
      exact himp_le_himp_left hxy
    · simp only [polyFunctor, top_inf_eq]
      exact le_himp
    · simp only [polyFunctor, top_inf_eq, himp_himp, inf_idem]
      exact le_rfl

theorem part2 (f g : D → D) (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (gc : GaloisConnection f g) : IsMonad (g ∘ f) ∧ IsPullbackPreserving (g ∘ f) := by
  refine ⟨⟨gc.monotone_u.comp gc.monotone_l, fun x => gc.le_u_l x,
    fun x => gc.monotone_u (gc.l_u_le (f x))⟩, fun x y => ?_⟩
  simp only [Function.comp, hf, gc.u_inf]

theorem part3a (f g : D → D) (b : D) (gc : GaloisConnection f g) :
    (∀ x, g (f x) = polyFunctor b ⊤ x) ↔ (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) := by
  constructor
  · intro h x y
    rw [gc.le_iff_le, h x]
    simp only [polyFunctor, top_inf_eq, le_himp_iff]
  · intro h x
    simp only [polyFunctor, top_inf_eq]
    refine le_antisymm ?_ ?_
    · rw [le_himp_iff, ← h]
      exact gc.l_u_le (f x)
    · rw [← gc.le_iff_le, h, ← le_himp_iff]

theorem part3b (f g : D → D) (b : D) (gc : GaloisConnection f g) :
    (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) ↔
      ((∀ x, f x = f (x ⊓ b)) ∧
        (∀ x y, x ≤ b → y ≤ b → f x ≤ f y → x ≤ y)) := by
  constructor
  · intro h
    refine ⟨fun x => le_antisymm ((h _ _).2 le_rfl) ((h _ _).2 ?_), ?_⟩
    · exact le_trans inf_le_left inf_le_left
    · intro x y hx _ hxy
      have := (h y x).1 hxy
      rwa [inf_eq_left.2 hx] at this
  · rintro ⟨h1, h2⟩ x y
    constructor
    · intro hyx
      rw [h1 y, h1 x] at hyx
      exact le_trans (h2 _ _ inf_le_right inf_le_right hyx) inf_le_left
    · intro hyb
      rw [h1 y, h1 x]
      exact gc.monotone_l (le_inf hyb inf_le_right)

theorem part4 (b : D) :
    InFa (fun x => b ⊓ x) ∧ GeneratesPolyMonad (fun x => b ⊓ x) ∧
      GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
      (∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x) := by
  have gc : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) := by
    intro x y
    simp only [le_himp_iff, inf_comm]
  have key : ∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
    intro x
    simp only [polyFunctor, top_inf_eq, himp_inf_distrib, himp_self, top_inf_eq]
  refine ⟨⟨fun x y => ?_, fun x y => inf_sup_left _ _ _, ⟨_, gc⟩⟩,
    ⟨_, gc, b, ⊤, le_top, key⟩, gc, key⟩
  show b ⊓ (x ⊓ y) = (b ⊓ x) ⊓ (b ⊓ y)
  rw [inf_inf_distrib_left]

theorem part5 (f g : D → D) (gc : GaloisConnection f g) :
    (IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x)) ∧
      ((∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y)) := by
  refine ⟨⟨fun h x => ?_, fun h => ?_⟩, ⟨fun h x y => ?_, fun h x => ?_⟩⟩
  · have := h.2.2.1 x ⊤ le_top
    simp only [Function.comp, top_inf_eq] at this
    exact this.symm
  · have hid : g ∘ f = id := funext h
    rw [hid]
    refine ⟨⟨monotone_id, fun _ => le_rfl, fun _ => le_rfl⟩, fun _ _ => rfl,
      fun x y hxy => (inf_eq_right.2 hxy).symm, fun x y hxy => ?_⟩
    simp only [id]
    exact (inf_eq_right.2 hxy).symm
  · rw [gc.le_iff_le, h]
  · refine le_antisymm ?_ (gc.le_u_l x)
    exact (h _ _).1 (gc.l_u_le (f x))

theorem part6 (hb : ∃ b : D, b ≠ ⊤) :
    ∃ f : D → D, InFa f ∧ GeneratesPolyMonad f ∧
      ∀ g : D → D, GaloisConnection f g → ¬ IsCartesianMonad (g ∘ f) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨h1, h2, _, _⟩ := part4 b
  refine ⟨fun x => b ⊓ x, h1, h2, fun g gc hc => hb ?_⟩
  have hid := (part5 _ g gc).1.1 hc
  have hemb := (part5 _ g gc).2.1 hid
  have : b ⊓ ⊤ ≤ b ⊓ b := by simp
  exact top_le_iff.1 ((hemb ⊤ b).1 this)

end OMA.S_mo_304958

open OMA.S_mo_304958 in
theorem OMA.solution : type_of% @OMA.S_mo_304958.main := fun _ _ =>
  ⟨part1, part2, fun f g b gc => ⟨part3a f g b gc, part3b f g b gc⟩, part4, part5, part6⟩
