-- Upstream: statements/mo-298494.lean (declaration OMA.S_mo_298494.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_298494
import Mathlib

open OMA.S_mo_298494

theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  intro i j hij ⟨f, hf⟩
  have hinj : Function.Injective (fun k : Fin 5 => ((k : ℕ) : ℂ)) := by
    intro a b h
    simp only [Nat.cast_inj] at h
    exact Fin.ext h
  let z : Configuration := ⟨fun k => ((k : ℕ) : ℂ), hinj⟩
  have hinj2 : Function.Injective (fun k : Fin 5 => 2 * ((k : ℕ) : ℂ)) := by
    intro a b h
    simp only [mul_eq_mul_left_iff, Nat.cast_inj] at h
    rcases h with h | h
    · exact Fin.ext h
    · norm_num at h
  let w : Configuration := ⟨fun k => 2 * ((k : ℕ) : ℂ), hinj2⟩
  have hrel : orbit z = orbit w := Quot.sound ⟨2, 0, by norm_num, fun k => by simp [z, w]⟩
  have h1 := hf z
  have h2 := hf w
  rw [hrel, h2] at h1
  simp only [z, w] at h1
  have hne : ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hij (hinj h)
  apply hne
  linear_combination h1
