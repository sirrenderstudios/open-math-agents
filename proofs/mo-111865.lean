import OMAStatements.S_mo_111865

/-!
Proof. The set of admissible radii is upward closed (the neighbourhoods grow and `v ≥ 0`), and
the rational test `ok` agrees with `admissible` at rational radii. By induction on `k`, the
bisection interval `(a, b)` satisfies: every admissible `r` is `≥ a`, the right end `b` is
admissible, and `b - a = (mass u univ + 1) / 2^k`. The base case holds since `b = mass u univ + 1`
is admissible (`mass u A ≤ mass u univ < b`) and every admissible radius is positive. In the step,
if the midpoint `m` is admissible we keep `(a, m)`; otherwise any admissible `r < m` would make `m`
admissible by upward closure, so all admissible radii are `≥ m`. The bounds on `sInf` follow
since the admissible set is nonempty (contains `b`) and bounded below by `0`.
-/

namespace OMA.S_mo_111865

theorem mono_adm {n : ℕ} {d : Fin n → Fin n → ℚ} {u v : Fin n → ℚ} (hv : ∀ i, 0 ≤ v i)
    {r s : ℝ} (hr : admissible d u v r) (hrs : r ≤ s) : admissible d u v s := by
  refine ⟨lt_of_lt_of_le hr.1 hrs, fun A => ?_⟩
  have h1 := hr.2 A
  have h2 : mass v (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < r) ≤
      mass v (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < s) := by
    unfold mass
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      obtain ⟨hj1, i, hi, hlt⟩ := hj
      exact ⟨hj1, i, hi, lt_of_lt_of_le hlt hrs⟩
    · intro j _ _
      exact hv j
  have h3 : ((mass v (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < r) : ℚ) : ℝ) ≤
      ((mass v (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < s) : ℚ) : ℝ) := by
    exact_mod_cast h2
  linarith

theorem ok_iff {n : ℕ} (d : Fin n → Fin n → ℚ) (u v : Fin n → ℚ) (q : ℚ) :
    ok d u v q ↔ admissible d u v (q : ℝ) := by
  unfold ok admissible
  have hf : ∀ A : Finset (Fin n),
      (Finset.univ.filter fun j => ∃ i ∈ A, (d i j : ℝ) < (q : ℝ)) =
        Finset.univ.filter fun j => ∃ i ∈ A, d i j < q := by
    intro A
    ext j
    simp [Rat.cast_lt]
  simp only [hf]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun A => by exact_mod_cast h A⟩
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun A => by exact_mod_cast h A⟩

end OMA.S_mo_111865

open OMA.S_mo_111865 in
theorem OMA.solution : type_of% @OMA.S_mo_111865.main := by
  intro n _ d _ _ _ _ u v hu hv k
  have inv : ∀ k : ℕ, (∀ r, admissible d u v r → ((bisect d u v k).1 : ℝ) ≤ r) ∧
      admissible d u v ((bisect d u v k).2 : ℝ) ∧
      (bisect d u v k).2 - (bisect d u v k).1 = (mass u Finset.univ + 1) / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [bisect]
      refine ⟨fun r hr => by simpa using hr.1.le, ?_, by ring⟩
      rw [← ok_iff]
      have hM : 0 ≤ mass u Finset.univ := Finset.sum_nonneg (fun i _ => hu i)
      refine ⟨by linarith, fun A => ?_⟩
      have hA : mass u A ≤ mass u Finset.univ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => hu i)
      have hB : 0 ≤ mass v (Finset.univ.filter fun j => ∃ i ∈ A, d i j < mass u Finset.univ + 1) :=
        Finset.sum_nonneg (fun i _ => hv i)
      linarith
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rcases h : bisect d u v k with ⟨a, b⟩
      rw [h] at h1 h2 h3
      simp only at h1 h2 h3
      have e : bisect d u v (k+1) =
          if ok d u v ((a+b)/2) then (a, (a+b)/2) else ((a+b)/2, b) := by
        simp only [bisect, h]
      rw [e]
      split_ifs with hm
      · refine ⟨h1, (ok_iff d u v _).mp hm, ?_⟩
        rw [pow_succ, ← div_div, ← h3]
        ring
      · refine ⟨fun r hr => ?_, h2, ?_⟩
        · by_contra hlt
          push Not at hlt
          exact hm ((ok_iff d u v ((a+b)/2)).mpr (mono_adm hv hr hlt.le))
        · rw [pow_succ, ← div_div, ← h3]
          ring
  obtain ⟨h1, h2, h3⟩ := inv k
  refine ⟨le_csInf ⟨_, h2⟩ h1, csInf_le ⟨0, fun r hr => hr.1.le⟩ h2, h3⟩
