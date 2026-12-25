import OMAStatements.S_mo_336103

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · intro X hX _
    have hcard : 4 ≤ X.card := hX
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hXX : X * X = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true]
      let Y : Finset (Equiv.Perm (Fin 3)) := X.image (fun x => g * x⁻¹)
      have hYcard : Y.card = X.card := Finset.card_image_of_injective _ (fun a b h => by
        have := mul_left_cancel h
        exact inv_injective this)
      have hsum : Fintype.card (Equiv.Perm (Fin 3)) < X.card + Y.card := by
        rw [hYcard, Fintype.card_perm, Fintype.card_fin]
        norm_num
        omega
      have hdisj : ¬ Disjoint X Y := by
        intro hd
        have hle := Finset.card_le_univ (X ∪ Y)
        rw [Finset.card_union_of_disjoint hd] at hle
        exact not_le_of_gt hsum hle
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨a, haX, haY⟩
      rw [Finset.mem_image] at haY
      rcases haY with ⟨b, hbX, hab⟩
      have hg : a * b = g := by rw [← hab]; group
      rw [← hg]
      exact Finset.mul_mem_mul haX hbX
    ext g
    simp only [Finset.mem_univ, iff_true]
    rcases hne with ⟨c, hcX⟩
    have hgc : g * c⁻¹ ∈ X * X := by rw [hXX]; exact Finset.mem_univ _
    have hg : (g * c⁻¹) * c = g := by group
    rw [← hg]
    exact Finset.mul_mem_mul hgc hcX
  · intro t ht
    by_contra hlt
    push_neg at hlt
    let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    obtain ⟨X, hXdef⟩ : ∃ X : Finset (Equiv.Perm (Fin 3)), X = {s01, s02, s12} := ⟨{s01, s02, s12}, rfl⟩
    have h01_02 : s01 ≠ s02 := fun h => by
      have := Equiv.congr_fun h 1
      have h1 : s01 1 = 0 := by simp [s01]
      have h2 : s02 1 = 1 := by simp [s02, Equiv.swap_apply_of_ne_of_ne]
      rw [h1, h2] at this
      exact absurd this (by decide)
    have h01_12 : s01 ≠ s12 := fun h => by
      have := Equiv.congr_fun h 0
      have h1 : s01 0 = 1 := by simp [s01]
      have h2 : s12 0 = 0 := by simp [s12, Equiv.swap_apply_of_ne_of_ne]
      rw [h1, h2] at this
      exact absurd this (by decide)
    have h02_12 : s02 ≠ s12 := fun h => by
      have := Equiv.congr_fun h 0
      have h1 : s02 0 = 2 := by simp [s02]
      have h2 : s12 0 = 0 := by simp [s12, Equiv.swap_apply_of_ne_of_ne]
      rw [h1, h2] at this
      exact absurd this (by decide)
    have hXcard : t < X.card := by
      have hc : X.card = 3 := by
        rw [hXdef]
        simp [h01_02, h01_12, h02_12]
      omega
    have hgen : Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [← Equiv.Perm.closure_isSwap]
      apply le_antisymm
      · exact Subgroup.closure_mono (by
          intro x hx
          rw [hXdef] at hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, 1, by decide, rfl⟩
          · exact ⟨0, 2, by decide, rfl⟩
          · exact ⟨1, 2, by decide, rfl⟩)
      · rw [Subgroup.closure_le]
        rintro x ⟨a, b, hab, rfl⟩
        apply Subgroup.subset_closure
        rw [hXdef]
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · left; rfl
        · right; left; rfl
        · left; exact Equiv.swap_comm 1 0
        · exact absurd rfl hab
        · right; right; rfl
        · right; left; exact Equiv.swap_comm 2 0
        · right; right; exact Equiv.swap_comm 2 1
        · exact absurd rfl hab
    have hXXX := ht X hXcard hgen
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ X * X * X := by
      rw [hXXX]; exact Finset.mem_univ _
    have hsign : ∀ y ∈ X, Equiv.Perm.sign y = -1 := by
      intro y hy
      rw [hXdef] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
      · exact Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)
      · exact Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)
    have h1' : (1 : Equiv.Perm (Fin 3)) ∈ (X * X) * X := h1
    rw [Finset.mem_mul] at h1'
    rcases h1' with ⟨ab, hab, c, hc, habc⟩
    rw [Finset.mem_mul] at hab
    rcases hab with ⟨a, ha, b, hb, hab_eq⟩
    have hsign_eq : Equiv.Perm.sign (a * b * c) = -1 := by
      rw [map_mul, map_mul, hsign a ha, hsign b hb, hsign c hc]
      ext; norm_num
    have hsign_one : Equiv.Perm.sign (a * b * c) = 1 := by
      rw [hab_eq, habc, map_one]
    have hcontra : (-1 : ℤ) = 1 := congrArg Units.val (hsign_eq.symm.trans hsign_one)
    norm_num at hcontra
