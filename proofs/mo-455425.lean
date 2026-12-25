import OMAStatements.S_mo_455425

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · exact ⟨fun _ _ h => by linarith, fun y => ⟨y - 1, by ring⟩⟩
  · have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
      have h101 : StrictMono (fun x : ℝ => x ^ 101) := Odd.strictMono_pow (by decide : Odd 101)
      have h3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
      intro a b hab
      linarith [h101 hab, h3 hab]
    refine ⟨hmono.injective, ?_⟩
    intro y
    have hcont : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
    set M : ℝ := |y| + 18
    have hM1 : 1 ≤ M := by linarith [abs_nonneg y]
    have hM3 : M ≤ M ^ 3 := by
      have hM2 : M ≤ M ^ 2 := by nlinarith
      nlinarith
    have hM101 : 0 ≤ M ^ 101 := by positivity
    have hhi : y ≤ M ^ 101 + M ^ 3 + 17 := by
      linarith [le_abs_self y]
    have hlo : (-M) ^ 101 + (-M) ^ 3 + 17 ≤ y := by
      have hodd101 : (-M) ^ 101 = -(M ^ 101) := Odd.neg_pow (by decide : Odd 101) M
      have hodd3 : (-M) ^ 3 = -(M ^ 3) := Odd.neg_pow (by decide : Odd 3) M
      rw [hodd101, hodd3]
      linarith [neg_abs_le y]
    have hmem : y ∈ Set.Icc ((-M) ^ 101 + (-M) ^ 3 + 17) (M ^ 101 + M ^ 3 + 17) := ⟨hlo, hhi⟩
    rcases intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
