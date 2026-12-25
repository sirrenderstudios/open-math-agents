import OMAStatements.S_mo_253095

private def s2 : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]
private def sg2 : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, -1]]

private def s4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]
private def sg4 : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1]]

private def s8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]
private def sg8 : Fin 8 → Fin 8 → ℤ :=
  ![![1,  1,  1,  1,  1,  1,  1,  1],
    ![1, -1,  1, -1,  1, -1, -1,  1],
    ![1, -1, -1,  1,  1,  1, -1, -1],
    ![1,  1, -1, -1,  1, -1,  1, -1],
    ![1, -1, -1, -1, -1,  1,  1,  1],
    ![1,  1, -1,  1, -1, -1, -1,  1],
    ![1,  1,  1, -1, -1,  1, -1, -1],
    ![1, -1,  1,  1, -1, -1,  1, -1]]

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨s2, sg2, by decide, ?_⟩
    intro x i k
    fin_cases i <;> fin_cases k <;> simp [s2, sg2, Fin.sum_univ_two] <;> ring
  · refine ⟨s4, sg4, by decide, ?_⟩
    intro x i k
    fin_cases i <;> fin_cases k <;> simp [s4, sg4, Fin.sum_univ_four] <;> ring
  · refine ⟨s8, sg8, by decide, ?_⟩
    intro x i k
    fin_cases i <;> fin_cases k <;> simp [s8, sg8, Fin.sum_univ_eight] <;> ring
