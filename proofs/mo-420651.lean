-- Upstream: statements/mo-420651.lean (declaration OMA.S_mo_420651.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_420651
import Mathlib

open OMA.S_mo_420651

theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  have hmul : ∀ M N, cornerEmbed (M * N) = cornerEmbed M * cornerEmbed N := by
    intro M N
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hstar : ∀ M, cornerEmbed (star M) = star (cornerEmbed M) := by
    intro M
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerEmbed, Matrix.star_apply]
  have hone : cornerEmbed 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerEmbed]
  have hinj : ∀ A B, cornerEmbed A = cornerEmbed B → A = B := by
    intro A B h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 2
    have e10 := congrFun (congrFun h 2) 0
    have e11 := congrFun (congrFun h 2) 2
    simp [cornerEmbed] at e00 e01 e10 e11
    ext i j
    fin_cases i <;> fin_cases j <;> simpa
  have hmem : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, cornerEmbed U.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    intro U
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · rw [← hstar, ← hmul, Unitary.star_mul_self_of_mem U.2, hone]
    · rw [← hstar, ← hmul, Unitary.mul_star_self_of_mem U.2, hone]
  let φ : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ :=
    { toFun := fun U => ⟨cornerEmbed U.1, hmem U⟩
      map_one' := Subtype.ext hone
      map_mul' := fun U V => Subtype.ext (hmul U.1 V.1) }
  refine ⟨⟨φ, fun U => rfl, fun U V h => ?_⟩, ?_⟩
  · exact Subtype.ext (hinj _ _ (congrArg Subtype.val h))
  intro H V W _ _ _ _ _ ρV ρW hirr T hT heq
  rcases hirr (LinearMap.range T) (by
    rintro h _ ⟨v, rfl⟩
    exact ⟨ρV h v, (heq h v)⟩) with h | h
  · exact absurd (LinearMap.range_eq_bot.mp h) hT
  · exact LinearMap.range_eq_top.mp h
