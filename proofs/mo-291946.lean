import OMAStatements.S_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hnat : 2 * ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) + (2 * z).choose z = 4 ^ z := by
    have hsum : ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i = 4 ^ z := by
      rw [Nat.sum_range_choose, show 4 ^ z = 2 ^ (2 * z) by rw [pow_mul]; norm_num]
    have hsplit1 : ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i =
        (∑ i ∈ Finset.range z, (2 * z).choose i) + (2 * z).choose z +
        (∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i) := by
      have h1 : Finset.range (2 * z + 1) = Finset.range (z + 1) ∪ Finset.Ico (z + 1) (2 * z + 1) := by
        ext i; simp; omega
      have hdisj : Disjoint (Finset.range (z + 1)) (Finset.Ico (z + 1) (2 * z + 1)) := by
        rw [Finset.disjoint_left]; intro i hi; simp at hi ⊢; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hleft : ∑ i ∈ Finset.range z, (2 * z).choose i = ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) := by
      refine Finset.sum_bij (fun i _ => z - i) ?_ ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
      · intro k hk; simp at hk; refine ⟨z - k, by simp; omega, by omega⟩
      · intro i hi; simp at hi; congr 1; omega
    have hright : ∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i =
        ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) := by
      refine Finset.sum_bij (fun i _ => i - z) ?_ ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp at hi₁ hi₂; omega
      · intro k hk; simp at hk; refine ⟨z + k, by simp; omega, by omega⟩
      · intro i hi
        simp at hi
        rw [← Nat.choose_symm (by omega : i ≤ 2 * z)]
        congr 1; omega
    omega
  have hq : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) +
      ((2 * z).choose z : ℚ) = (4 : ℚ) ^ z := by
    exact_mod_cast hnat
  linarith
