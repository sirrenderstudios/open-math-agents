-- Upstream: statements/mo-360295.lean (declaration OMA.S_mo_360295.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_360295
import Mathlib

open OMA.S_mo_360295

theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  let a : FreeGroup Bool := FreeGroup.of true
  let b : FreeGroup Bool := FreeGroup.of false
  let h : (Bool → ℤ) →+ (Fin 4 → ℤ) :=
    { toFun := fun w => ![0, w true, w true + w false, w false]
      map_zero' := by
        funext i; fin_cases i <;> simp
      map_add' := by
        intro x y; funext i; fin_cases i <;> simp <;> ring }
  refine ⟨![a, b, a⁻¹, b⁻¹], fun _ => 1, h, ?_, ?_, ?_⟩
  · intro c
    funext i
    simp [pull₀]
  · intro w
    funext i
    fin_cases i <;> simp [pull₁, delta, h, a, b]
  · simp only [loop, mul_one, isConj_one_left]
    intro hc
    have := congrArg (FreeGroup.lift (fun x : Bool => if x then
      (Equiv.swap (0 : Fin 3) 1) else (Equiv.swap (1 : Fin 3) 2))) hc
    simp only [map_mul, map_inv, map_one, a, b] at this
    have h2 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) this
    simp at h2
    revert h2
    decide
