-- Upstream: statements/mo-49479.lean (declaration OMA.S_mo_49479.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_49479
import Mathlib

open OMA.S_mo_49479

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  have mk : ∀ (G R : Type) [Group G] [CommRing R] (ψ : G → R), ψ 1 = 0 →
      (∀ g h, ψ (g * h) = ψ g + ψ h) →
      ∃ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R,
        ∀ g : G, (ρ g : Matrix (Fin 2) (Fin 2) R) = !![1, ψ g; 0, 1] := by
    intro G R _ _ ψ h1 hm
    refine ⟨{ toFun := fun g => ⟨!![1, ψ g; 0, 1], by simp [Matrix.det_fin_two]⟩
              map_one' := ?_
              map_mul' := ?_ }, fun g => rfl⟩
    · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [h1]
    · intro g h
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      show (!![1, ψ (g * h); 0, 1] : Matrix (Fin 2) (Fin 2) R) i j =
        (!![1, ψ g; 0, 1] * !![1, ψ h; 0, 1] : Matrix (Fin 2) (Fin 2) R) i j
      fin_cases i <;> fin_cases j <;> simp [hm, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  refine ⟨fun R _ => ?_, fun G R _ _ ψ => ⟨?_, fun ⟨h1, hm⟩ => mk G R ψ h1 hm⟩⟩
  · obtain ⟨φ, hφ⟩ := mk (Multiplicative R) R Multiplicative.toAdd (by simp) (fun g h => by simp)
    refine ⟨φ, fun a b hab => ?_, fun a => by simpa using hφ (Multiplicative.ofAdd a), fun a n => ?_⟩
    · have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R => (M : Matrix (Fin 2) (Fin 2) R) 0 1) hab
      simp only [hφ] at this
      simpa using this
    · rw [← map_pow, hφ]
      simp [← ofAdd_nsmul, nsmul_eq_mul]
  · rintro ⟨ρ, h⟩
    refine ⟨?_, fun g k => ?_⟩
    · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) (h 1)
      simpa using this.symm
    · have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) (h (g * k))
      simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, h] at e
      simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using e.symm
