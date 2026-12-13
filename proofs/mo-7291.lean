-- Upstream: statements/mo-7291.lean (declaration OMA.S_mo_7291.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_7291
import Mathlib

open OMA.S_mo_7291

namespace OMA.Aux7291

open Matrix MatrixGroups

variable {R : Type} [CommRing R] {S : Type} [CommRing S]

def D (a b : ℕ) : SL(a, R) × SL(b, R) →* SL(a + b, R) where
  toFun x := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1.1 0 0 x.2.1), by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, x.1.2, x.2.2, one_mul]⟩
  map_one' := by apply Subtype.ext; simp [Matrix.fromBlocks_one]
  map_mul' x y := by
    apply Subtype.ext
    show Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (x.1.1 * y.1.1) 0 0 (x.2.1 * y.2.1)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1.1 0 0 x.2.1) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks y.1.1 0 0 y.2.1)
    simp [Matrix.fromBlocks_multiply]

theorem D_val (a b : ℕ) (x : SL(a, R) × SL(b, R)) :
    (D a b x).1 = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks x.1.1 0 0 x.2.1) := rfl

theorem D_apply (a b : ℕ) (x : SL(a, R) × SL(b, R)) (i j : Fin (a + b)) :
    (D a b x).1 i j =
      if hi : i.val < a then
        (if hj : j.val < a then x.1.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else
        (if hj : j.val < a then 0 else x.2.1 ⟨i - a, by omega⟩ ⟨j - a, by omega⟩) := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => rw [D_val]; simp
    | right j => rw [D_val]; simp
  | right i =>
    induction j using Fin.addCases with
    | left j => rw [D_val]; simp
    | right j => rw [D_val]; simp

theorem D_map (f : R →+* S) (a b : ℕ) (A : SL(a, R)) (B : SL(b, R)) :
    D a b (SpecialLinearGroup.map f A, SpecialLinearGroup.map f B)
      = SpecialLinearGroup.map f (D a b (A, B)) := by
  apply Subtype.ext
  ext i j
  rw [D_apply]
  simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [D_apply]
  split_ifs <;> simp

theorem D_trace (a b : ℕ) (x : SL(a, R) × SL(b, R)) :
    Matrix.trace (D a b x).1 = Matrix.trace x.1.1 + Matrix.trace x.2.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [D_apply]

def emb (a b : ℕ) : SL(a, R) →* SL(a + b, R) := (D a b).comp (MonoidHom.inl _ _)

theorem emb_def (a b : ℕ) (A : SL(a, R)) : emb a b A = D a b (A, 1) := rfl

theorem emb_apply (a b : ℕ) (A : SL(a, R)) (i j : Fin (a + b)) :
    (emb a b A).1 i j =
      if hi : i.val < a then
        (if hj : j.val < a then A.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if i = j then 1 else 0 := by
  rw [emb_def, D_apply]
  split_ifs <;> simp_all [Matrix.one_apply, Fin.ext_iff] <;> omega

theorem emb_inj (a b : ℕ) : Function.Injective (emb (R := R) a b) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have := congrArg (fun M : SL(a + b, R) => M.1 (Fin.castAdd b i) (Fin.castAdd b j)) h
  simpa [emb_apply] using this

theorem emb_map (f : R →+* S) (a b : ℕ) (A : SL(a, R)) :
    emb a b (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (emb a b A) := by
  rw [emb_def, emb_def, ← D_map, map_one]

theorem emb_trace (a b : ℕ) (A : SL(a, R)) :
    Matrix.trace (emb a b A).1 = Matrix.trace A.1 + (b : R) := by
  rw [emb_def, D_trace]
  simp

def dual (a : ℕ) : SL(a, R) →* SL(a, R) where
  toFun A := ⟨(A⁻¹).1ᵀ, by rw [Matrix.det_transpose, (A⁻¹).2]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' A B := by
    apply Subtype.ext
    show ((A * B)⁻¹).1ᵀ = (A⁻¹).1ᵀ * (B⁻¹).1ᵀ
    rw [_root_.mul_inv_rev]
    show ((B⁻¹).1 * (A⁻¹).1)ᵀ = _
    rw [Matrix.transpose_mul]

theorem dual_def (a : ℕ) (A : SL(a, R)) (i j : Fin a) : (dual a A).1 i j = (A⁻¹).1 j i := rfl

theorem dual_inj (a : ℕ) : Function.Injective (dual (R := R) a) := by
  intro A B h
  have h2 : (A⁻¹).1 = (B⁻¹).1 := by
    ext i j
    have := congrArg (fun M : SL(a, R) => M.1 j i) h
    simpa only [dual_def] using this
  exact inv_injective (Subtype.ext h2)

theorem dual_map (f : R →+* S) (a : ℕ) (A : SL(a, R)) :
    dual a (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (dual a A) := by
  apply Subtype.ext
  ext i j
  rw [dual_def, ← map_inv]
  rfl

theorem dual_trace (a : ℕ) (A : SL(a, R)) :
    Matrix.trace (dual a A).1 = Matrix.trace (A⁻¹).1 := by
  simp only [Matrix.trace, Matrix.diag_apply, dual_def]

def A3 : SL(3, R) := ⟨!![2, 1, 1; 1, 1, 1; 1, 0, 1], by simp [Matrix.det_fin_three] <;> norm_num⟩

def B3 : SL(3, R) := ⟨!![1, -1, 0; 0, 1, -1; -1, 1, 1], by simp [Matrix.det_fin_three] <;> norm_num⟩

theorem A3_inv : (A3 (R := R))⁻¹ = B3 := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  ext i j
  show ((A3 (R := R)).1 * (B3 (R := R)).1) i j = (1 : Matrix (Fin 3) (Fin 3) R) i j
  fin_cases i <;> fin_cases j <;>
    simp [A3, B3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

theorem A3_trace : Matrix.trace (A3 (R := R)).1 = 4 := by
  simp [A3, Matrix.trace, Fin.sum_univ_three]; norm_num

theorem B3_trace : Matrix.trace (B3 (R := R)).1 = 3 := by
  simp [B3, Matrix.trace, Fin.sum_univ_three]; norm_num

def A2 : SL(2, R) := ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem A2_trace : Matrix.trace (A2 (R := R)).1 = 3 := by
  simp [A2, Matrix.trace, Fin.sum_univ_two]; norm_num

def J : SL(2, R) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

theorem J_conj (A : SL(2, R)) : J * A = dual 2 A * J := by
  apply Subtype.ext
  ext i j
  show ((J (R := R)).1 * A.1) i j = ((A⁻¹).1ᵀ * (J (R := R)).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

theorem J_map (f : R →+* S) : SpecialLinearGroup.map f (J (R := R)) = J := by
  apply Subtype.ext
  ext i j
  show f ((J (R := R)).1 i j) = (J (R := S)).1 i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem nc3 [Nontrivial R] (l k : ℕ) :
    Matrix.trace (emb (3 + l) k (emb 3 l (A3 (R := R)))).1 ≠
      Matrix.trace (emb (3 + l) k (dual (3 + l) (emb 3 l (A3 (R := R))))).1 := by
  rw [emb_trace, emb_trace, emb_trace, dual_trace, ← map_inv, A3_inv, emb_trace, A3_trace,
    B3_trace]
  intro h
  have : (1 : R) = 0 := by linear_combination h
  exact one_ne_zero this

def psi (n k : ℕ) : SL(n, R) →* SL(n + (n + k), R) :=
  (D n (n + k)).comp ((MonoidHom.id _).prod (emb n k))

theorem psi_def (n k : ℕ) (A : SL(n, R)) : psi n k A = D n (n + k) (A, emb n k A) := rfl

theorem psi_apply (n k : ℕ) (A : SL(n, R)) (i j : Fin (n + (n + k))) :
    (psi n k A).1 i j =
      if hi1 : i.val < n then
        if hj1 : j.val < n then
          A.1 ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
        else 0
      else if hi2 : i.val < 2 * n then
        if hj2 : n ≤ j.val ∧ j.val < 2 * n then
          A.1 ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩
        else 0
      else if i = j then 1 else 0 := by
  rw [psi_def, D_apply]
  simp only [emb_apply]
  split_ifs <;> first | rfl | omega | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff] <;> omega)

theorem psi_inj (n k : ℕ) : Function.Injective (psi (R := R) n k) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have := congrArg (fun M : SL(n + (n + k), R) =>
    M.1 (Fin.castAdd (n + k) i) (Fin.castAdd (n + k) j)) h
  simpa [psi_apply] using this

theorem psi_map (f : R →+* S) (n k : ℕ) (A : SL(n, R)) :
    psi n k (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (psi n k A) := by
  rw [psi_def, psi_def, emb_map, D_map]

theorem psi_trace (n k : ℕ) (A : SL(n, R)) :
    Matrix.trace (psi n k A).1 = Matrix.trace A.1 + (Matrix.trace A.1 + (k : R)) := by
  rw [psi_def, D_trace, emb_trace]

theorem nc2 [Nontrivial R] (l k : ℕ) :
    Matrix.trace (emb (2 + l) (2 + l + k) (emb 2 l (A2 (R := R)))).1 ≠
      Matrix.trace (psi (2 + l) k (emb 2 l (A2 (R := R)))).1 := by
  rw [emb_trace, psi_trace, emb_trace, A2_trace]
  intro h
  push_cast at h
  have : (1 : R) = 0 := by linear_combination -h
  exact one_ne_zero this

theorem p1 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective
      (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℤ_[p])) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have := congrArg (fun M : SL(n, ℤ_[p]) => M.1 i j) h
  simpa using this

theorem p3a (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (φ : SL(n, ℤ_[p]) →* SL(m, ℤ_[p])) (hφ : Function.Injective φ)
    (g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) :
    ∃ φ' : SL(n, ℤ_[p]) →* SL(m, ℤ_[p]),
      Function.Injective φ' ∧
      ∀ A : SL(n, ℤ_[p]),
        (φ' A : Matrix (Fin m) (Fin m) ℤ_[p]) =
          (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
            ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) := by
  refine ⟨{ toFun := fun A => ⟨g.1 * (φ A).1 * g⁻¹.1, by rw [Matrix.det_units_conj, (φ A).2]⟩
            map_one' := by apply Subtype.ext; simp
            map_mul' := fun A B => by
              apply Subtype.ext
              show g.1 * (φ (A * B)).1 * g⁻¹.1 = (g.1 * (φ A).1 * g⁻¹.1) * (g.1 * (φ B).1 * g⁻¹.1)
              rw [map_mul]
              show g.1 * ((φ A).1 * (φ B).1) * g⁻¹.1 = _
              simp [mul_assoc] }, ?_, fun A => rfl⟩
  intro A B h
  apply hφ
  apply Subtype.ext
  have h2 : g.1 * (φ A).1 * g⁻¹.1 = g.1 * (φ B).1 * g⁻¹.1 := congrArg Subtype.val h
  have h3 := congrArg (fun M => g⁻¹.1 * M * g.1) h2
  simpa [mul_assoc] using h3

theorem p3b (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (φ : SL(n, ℤ_[p]) →* SL(m, ℤ_[p])) (hφ : Function.Injective φ)
    (φZ : SL(n, ℤ) →* SL(m, ℤ))
    (hc : ∀ A : SL(n, ℤ),
        φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ A))
    (g : SL(m, ℤ)) :
    ∃ (φ' : SL(n, ℤ_[p]) →* SL(m, ℤ_[p])) (φZ' : SL(n, ℤ) →* SL(m, ℤ)),
      Function.Injective φ' ∧
      (∀ A : SL(n, ℤ_[p]),
        φ' A = Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g * φ A *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)⁻¹) ∧
      (∀ A : SL(n, ℤ),
        φ' (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ' A)) := by
  refine ⟨(MulAut.conj (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)).toMonoidHom.comp φ,
    (MulAut.conj g).toMonoidHom.comp φZ, ?_, fun A => rfl, ?_⟩
  · exact (MulAut.conj _).injective.comp hφ
  · intro A
    simp [hc, MulAut.conj_apply]

end OMA.Aux7291

open OMA.Aux7291 Matrix MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_7291.main := by
  refine ⟨p1, ?_, ?_, ?_⟩
  · intro p _ n m hnm
    obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    refine ⟨emb n k, (emb n k).comp (dual n), emb_inj n k, (emb_inj n k).comp (dual_inj n),
      emb_apply n k, ?_, ⟨emb n k, emb_inj n k, fun A => emb_map _ n k A⟩,
      ⟨(emb n k).comp (dual n), (emb_inj n k).comp (dual_inj n), ?_⟩, ?_, ?_⟩
    · intro A i j
      rw [MonoidHom.comp_apply, emb_apply]
      rfl
    · intro A
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, dual_map, emb_map]
    · rintro h3 ⟨g, hg⟩
      obtain ⟨l, rfl⟩ : ∃ l, n = 3 + l := ⟨n - 3, by omega⟩
      have ht := congrArg Matrix.trace (hg (emb 3 l A3))
      rw [Matrix.trace_units_conj] at ht
      exact nc3 l k ht
    · intro h2
      subst h2
      refine ⟨emb 2 k J, fun A => ?_⟩
      rw [← emb_map, J_map, ← map_inv, ← map_mul, ← map_mul, MonoidHom.comp_apply]
      congr 1
      rw [mul_inv_eq_iff_eq_mul]
      exact J_conj A
  · intro p _ n m φ hφ
    exact ⟨fun g => p3a p n m φ hφ g, fun φZ hc g => p3b p n m φ hφ φZ hc g⟩
  · intro p _ n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, m = n + (n + k) := ⟨m - 2 * n, by omega⟩
    refine ⟨emb n (n + k), psi n k, emb_inj _ _, psi_inj n k, emb_apply _ _, psi_apply n k,
      ⟨psi n k, psi_inj n k, fun A => psi_map _ n k A⟩, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = 2 + l := ⟨n - 2, by omega⟩
    have ht := congrArg Matrix.trace (hg (emb 2 l A2))
    rw [Matrix.trace_units_conj] at ht
    exact nc2 l k ht
