-- Upstream: statements/mse-1558028.lean (declaration OMA.S_mse_1558028.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mse_1558028
import Mathlib

open OMA.S_mse_1558028

namespace SB1558028

universe u

lemma face {H G : Type u} [Group H] [Group G] (f : H →* G) (n : ℕ) (k : Fin (n + 2))
    (x : BarSimplex H (n + 1)) : barMap f (barFace k x) = barFace k (barMap f x) := by
  funext i
  simp only [barMap, barFace]
  split_ifs <;> simp [map_mul]

lemma degen {H G : Type u} [Group H] [Group G] (f : H →* G) (n : ℕ) (k : Fin (n + 1))
    (x : BarSimplex H n) : barMap f (barDegen k x) = barDegen k (barMap f x) := by
  funext i
  simp only [barMap, barDegen]
  split_ifs <;> simp

end SB1558028

open SB1558028 in
theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨fun H G _ _ f n => ⟨face f n, degen f n⟩, ?_, ?_, ?_⟩
  · intro H G _ _ f hf
    exact ⟨MonoidHom.mk' f hf, fun _ => rfl, fun n k x => face _ n k x⟩
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · unfold IsZ2Cocycle2 z2Add; decide
    · unfold IsZ2Cocycle2 z2Add; decide
    · rintro ⟨h, hh⟩
      have e1 := hh false false
      have e2 := hh true true
      cases hp : h false <;> cases hq : h true <;> simp_all [z2Add]
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · unfold IsZ2Cocycle3 z2Add; decide
    · rintro ⟨μ, hμ⟩
      have e1 := hμ false false false
      have e2 := hμ true true true
      have e3 := hμ true false true
      have e4 := hμ false true true
      have e5 := hμ true true false
      have e6 := hμ true false false
      have e7 := hμ false true false
      have e8 := hμ false false true
      cases hp : μ false false <;> cases hq : μ false true <;> cases hr : μ true false <;>
        cases hs : μ true true <;> simp_all [z2Add]
