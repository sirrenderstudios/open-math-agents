-- Upstream: statements/mo-297275.lean (declaration OMA.S_mo_297275.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_297275
import Mathlib

open OMA.S_mo_297275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have hc : CrossesOnce (n := 1) [((0 : Fin 1), true)] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [crossedPairs] <;> decide
  have h1 := h 1 _ hc
  let φ : Braid 1 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
      intro r hr
      rcases hr with ⟨i, j, hij⟩ | ⟨i, j, hij⟩
      · have := j.isLt; omega
      · have := j.isLt; omega)
  have h2 := congrArg φ h1
  simp [braidOf, φ] at h2
