import OMAStatements.S_mo_117562

theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  refine ⟨⟨by simp [Fintype.card_perm], ?_⟩, ?_, ?_, ?_⟩
  · intro s t
    constructor
    · rintro ⟨i, j, hij, rfl⟩ h
      have h1 : Equiv.swap i j = 1 := by simpa using h.symm
      have := congr_arg (fun f : Equiv.Perm (Fin 2) => f i) h1
      simp at this; exact hij this.symm
    · intro hne
      refine ⟨0, 1, by decide, ?_⟩
      have hst : s⁻¹ * t ≠ 1 := by
        intro h1; apply hne
        calc s = s * 1 := (mul_one s).symm
          _ = s * (s⁻¹ * t) := by rw [h1]
          _ = t := mul_inv_cancel_left s t
      have h2 : s⁻¹ * t = Equiv.swap 0 1 := by
        have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by simp [Fintype.card_perm]
        have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, hcard, Finset.card_pair]
          intro h
          have := congr_arg (fun f : Equiv.Perm (Fin 2) => f 0) h
          simp at this
        have hmem : s⁻¹ * t ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
          rw [← hu]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hst
      calc t = s * (s⁻¹ * t) := (mul_inv_cancel_left s t).symm
        _ = s * Equiv.swap 0 1 := by rw [h2]
  · decide +kernel
  · decide +kernel
  · intro s t
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      rw [map_mul, Equiv.Perm.sign_swap hij]
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;> simp [hs]
    · intro hne
      have hsign : Equiv.Perm.sign (s⁻¹ * t) = -1 := by
        rw [map_mul, map_inv]
        have hs := Int.units_eq_one_or (Equiv.Perm.sign s)
        have ht := Int.units_eq_one_or (Equiv.Perm.sign t)
        rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp_all
      have hmem : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p = -1 →
          p = Equiv.swap 0 1 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2 := by
        decide +kernel
      rcases hmem (s⁻¹ * t) hsign with h | h | h
      · exact ⟨0, 1, by decide, by rw [← h, mul_inv_cancel_left]⟩
      · exact ⟨0, 2, by decide, by rw [← h, mul_inv_cancel_left]⟩
      · exact ⟨1, 2, by decide, by rw [← h, mul_inv_cancel_left]⟩
