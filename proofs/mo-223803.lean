import OMAStatements.S_mo_223803

open OMA.S_mo_223803 Polynomial

section ListPoly

variable {R : Type*} [CommRing R]

private noncomputable def toPoly : List R → R[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

private def polyAdd : List R → List R → List R
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: polyAdd l₁ l₂

private def polyNeg : List R → List R
  | [] => []
  | a :: l => (-a) :: polyNeg l

private def polyScale (c : R) : List R → List R
  | [] => []
  | a :: l => (c * a) :: polyScale c l

private def polyMul : List R → List R → List R
  | [], _ => []
  | a :: l₁, l₂ => polyAdd (polyScale a l₂) (0 :: polyMul l₁ l₂)

private def polyPow (l : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => polyMul l (polyPow l n)

private lemma toPoly_add (l₁ l₂ : List R) : toPoly (polyAdd l₁ l₂) = toPoly l₁ + toPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [polyAdd, toPoly]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [polyAdd, toPoly]
    | cons b l₂ => simp [polyAdd, toPoly, ih, map_add]; ring

private lemma toPoly_neg (l : List R) : toPoly (polyNeg l) = -toPoly l := by
  induction l with
  | nil => simp [polyNeg, toPoly]
  | cons a l ih => simp [polyNeg, toPoly, ih, map_neg]; ring

private lemma toPoly_scale (c : R) (l : List R) : toPoly (polyScale c l) = C c * toPoly l := by
  induction l with
  | nil => simp [polyScale, toPoly]
  | cons a l ih => simp [polyScale, toPoly, ih, map_mul]; ring

private lemma toPoly_mul (l₁ l₂ : List R) : toPoly (polyMul l₁ l₂) = toPoly l₁ * toPoly l₂ := by
  induction l₁ with
  | nil => simp [polyMul, toPoly]
  | cons a l₁ ih =>
    simp [polyMul, toPoly, toPoly_add, toPoly_scale, ih]; ring

private lemma toPoly_pow (l : List R) (n : ℕ) : toPoly (polyPow l n) = (toPoly l) ^ n := by
  induction n with
  | zero => simp [polyPow, toPoly]
  | succ n ih => simp [polyPow, toPoly_mul, ih, pow_succ']

private def isZeroList [DecidableEq R] : List R → Bool
  | [] => true
  | a :: l => decide (a = 0) && isZeroList l

private lemma toPoly_eq_zero_of_isZeroList [DecidableEq R] (l : List R)
    (h : isZeroList l = true) : toPoly l = 0 := by
  induction l with
  | nil => simp [toPoly]
  | cons a l ih =>
    simp only [isZeroList, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [toPoly, h.1, ih h.2]

private def mirList (p i : ℕ) (Y : List (ZMod p)) : List (ZMod p) :=
  ((List.range (p - 1)).map (fun k =>
    polyScale (((k + 1 : ℕ) : ZMod p) ^ (i - 1)) (polyPow Y (k + 1)))).foldr polyAdd []

private lemma toPoly_foldr_add (ls : List (List R)) :
    toPoly (ls.foldr polyAdd []) = (ls.map toPoly).sum := by
  induction ls with
  | nil => simp [toPoly]
  | cons l ls ih => simp [toPoly_add, ih]

private lemma toPoly_mirList (p i : ℕ) (Y : List (ZMod p)) :
    toPoly (mirList p i Y) = mir p i (toPoly Y) := by
  unfold mirList mir
  rw [toPoly_foldr_add, List.map_map]
  have h1 : (List.range (p - 1)).map (fun k => toPoly (polyScale (((k + 1 : ℕ) : ZMod p) ^ (i - 1)) (polyPow Y (k + 1)))) =
      (List.range (p - 1)).map (fun k => C (((k + 1 : ℕ) : ZMod p) ^ (i - 1)) * (toPoly Y) ^ (k + 1)) := by
    congr 1; funext k; rw [toPoly_scale, toPoly_pow]
  change ((List.range (p - 1)).map (fun k => toPoly (polyScale (((k + 1 : ℕ) : ZMod p) ^ (i - 1)) (polyPow Y (k + 1))))).sum = _
  rw [h1]
  have hlist : ∀ (n : ℕ) (f : ℕ → (ZMod p)[X]), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [hlist]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro k hk; simp at hk; exact ⟨k - 1, by simp; omega, by omega⟩
  · intro k _; rfl

private def relDiffList (p : ℕ) : List (ZMod p) :=
  let lx : List (ZMod p) := [0, 1]
  let l1mx : List (ZMod p) := [1, -1]
  let lhs := polyPow (mirList p (p - 1) lx) 2
  let xp := polyPow lx p
  let t1 := polyMul (polyScale (-2) xp) (mirList p (p - 2) lx)
  let t2 := polyMul (polyScale (-2) (polyAdd [1] (polyNeg xp))) (mirList p (p - 2) l1mx)
  polyAdd lhs (polyNeg (polyAdd t1 t2))

private lemma toPoly_relDiffList (p : ℕ) :
    toPoly (relDiffList p) =
      mir p (p - 1) X ^ 2 -
        (-2 * X ^ p * mir p (p - 2) X - 2 * (1 - X ^ p) * mir p (p - 2) (1 - X)) := by
  have hlx : toPoly ([0, 1] : List (ZMod p)) = X := by simp [toPoly]
  have hl1mx : toPoly ([1, -1] : List (ZMod p)) = 1 - X := by simp [toPoly]; ring
  have h1 : toPoly ([1] : List (ZMod p)) = 1 := by simp [toPoly]
  unfold relDiffList
  simp only [toPoly_add, toPoly_neg, toPoly_mul, toPoly_scale, toPoly_pow, toPoly_mirList,
    hlx, hl1mx, h1, map_neg, map_ofNat]
  ring

private lemma check_primes :
    isZeroList (relDiffList 5) = true ∧
    isZeroList (relDiffList 7) = true ∧
    isZeroList (relDiffList 11) = true ∧
    isZeroList (relDiffList 13) = true := by
  decide +kernel

end ListPoly

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  have hchk := check_primes
  fin_cases hp
  · exact sub_eq_zero.mp (by rw [← toPoly_relDiffList 5]; exact toPoly_eq_zero_of_isZeroList _ hchk.1)
  · exact sub_eq_zero.mp (by rw [← toPoly_relDiffList 7]; exact toPoly_eq_zero_of_isZeroList _ hchk.2.1)
  · exact sub_eq_zero.mp (by rw [← toPoly_relDiffList 11]; exact toPoly_eq_zero_of_isZeroList _ hchk.2.2.1)
  · exact sub_eq_zero.mp (by rw [← toPoly_relDiffList 13]; exact toPoly_eq_zero_of_isZeroList _ hchk.2.2.2)
