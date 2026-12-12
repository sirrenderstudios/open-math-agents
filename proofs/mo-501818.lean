-- Upstream: statements/mo-501818.lean (declaration OMA.S_mo_501818.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_501818
import Mathlib

namespace OMA.S_mo_501818

open MulOpposite

section P1
variable {A : Type*} [Ring A]

def sbMulR (u : Aˣ) : A ≃+ A where
  toFun x := x * u
  invFun x := x * ↑u⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := add_mul x y _

theorem sb_iso (α β : A ≃+* A) : twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have hf : ∀ x, f x = x * f 1 := fun x => by simpa using hl x 1
    have hg : ∀ x, f.symm x = x * f.symm 1 := fun x => by
      apply f.injective
      rw [hl]
      simp only [AddEquiv.apply_symm_apply, mul_one]
    have h1 : f.symm 1 * f 1 = 1 := by rw [← hf, AddEquiv.apply_symm_apply]
    have h2 : f 1 * f.symm 1 = 1 := by rw [← hg, AddEquiv.symm_apply_apply]
    refine ⟨⟨f 1, f.symm 1, h2, h1⟩, fun a => ?_⟩
    have h := hr 1 (α.symm a)
    rw [one_mul, RingEquiv.apply_symm_apply, hf] at h
    show β (α.symm a) = f.symm 1 * a * f 1
    rw [mul_assoc, h, ← mul_assoc, h1, one_mul]
  · rintro ⟨u, hu⟩
    refine ⟨sbMulR u, fun a x => mul_assoc a x _, fun x b => ?_⟩
    have h := hu (α b)
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at h
    show x * α b * u = x * u * β b
    rw [h]
    simp [mul_assoc]

theorem sb_inner_refl : isInnerAut (RingEquiv.refl A) := ⟨1, fun a => by simp⟩

theorem sb_inner_trans (α β : A ≃+* A) (ha : isInnerAut α) (hb : isInnerAut β) :
    isInnerAut (α.trans β) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨w, hw⟩ := hb
  exact ⟨u * w, fun a => by simp [hu, hw, mul_inv_rev, mul_assoc]⟩

theorem sb_inner_symm (α : A ≃+* A) (ha : isInnerAut α) : isInnerAut α.symm := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u⁻¹, fun a => α.injective ?_⟩
  rw [RingEquiv.apply_symm_apply, hu]
  simp [mul_assoc]

theorem sb_inner_conj (α γ : A ≃+* A) (hg : isInnerAut γ) :
    isInnerAut ((α.symm.trans γ).trans α) := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨Units.map (α : A →* A) u, fun a => ?_⟩
  simp [hu]

theorem sb_center (α : A ≃+* A) (z : A) (hz : ∀ a, z * a = a * z) (a : A) :
    α z * a = a * α z := by
  have h := congrArg α (hz (α.symm a))
  simpa [map_mul] using h

theorem sb_center_inner (γ : A ≃+* A) (hg : isInnerAut γ) (z : A)
    (hz : ∀ a, z * a = a * z) : γ z = z := by
  obtain ⟨u, hu⟩ := hg
  rw [hu, mul_assoc, hz, Units.inv_mul_cancel_left]

end P1

theorem sb_center_mat {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (∀ B : Matrix (Fin n) (Fin n) R, A * B = B * A) ↔
      ∃! c : R, A = c • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
      (fun i j => (h (Matrix.single i j 1)).symm)
    have hcA : A = c • (1 : Matrix (Fin n) (Fin n) R) := by
      rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    refine ⟨c, hcA, fun d hd => ?_⟩
    have e : (c • (1 : Matrix (Fin n) (Fin n) R)) ⟨0, hn⟩ ⟨0, hn⟩ =
        (d • (1 : Matrix (Fin n) (Fin n) R)) ⟨0, hn⟩ ⟨0, hn⟩ := by rw [← hcA, ← hd]
    simpa using e.symm
  · rintro ⟨c, hc, -⟩ B
    rw [hc]
    simp [Matrix.smul_mul, Matrix.mul_smul]

section P3
variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
  [Module (Matrix (Fin n) (Fin n) R) M] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
  [SMulCommClass (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]

theorem sb_one : (∑ i : Fin n, Matrix.single i i (1 : R)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  · rw [Matrix.one_apply_ne h, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.single_apply]
    split_ifs with h'
    · exact absurd (h'.1.symm.trans h'.2) h
    · rfl

theorem sb_ll (a b c d : Fin n) (z : M) :
    Matrix.single a b (1 : R) • Matrix.single c d (1 : R) • z =
      if b = c then Matrix.single a d (1 : R) • z else 0 := by
  rw [← mul_smul]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne (h := h), zero_smul]

theorem sb_rr (a b c d : Fin n) (z : M) :
    op (Matrix.single a b (1 : R)) • op (Matrix.single c d (1 : R)) • z =
      if d = a then op (Matrix.single c b (1 : R)) • z else 0 := by
  rw [← mul_smul, ← op_mul]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne (h := h), op_zero, zero_smul]

theorem sb_hs (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    Matrix.single a b (A a b) = (A a b • (1 : Matrix (Fin n) (Fin n) R)) * Matrix.single a b 1 := by
  rw [smul_mul_assoc, one_mul, Matrix.smul_single, smul_eq_mul, mul_one]

theorem sb_ht (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    Matrix.single a b (A a b) = Matrix.single a b 1 * (A a b • (1 : Matrix (Fin n) (Fin n) R)) := by
  rw [mul_smul_comm, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]

theorem sb_sc (a b : Fin n) (c : R) (z : M) :
    Matrix.single a b (1 : R) • (c • (1 : Matrix (Fin n) (Fin n) R)) • z =
      (c • (1 : Matrix (Fin n) (Fin n) R)) • Matrix.single a b (1 : R) • z := by
  rw [← mul_smul, ← mul_smul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem sb_Az (A : Matrix (Fin n) (Fin n) R) (z : M) :
    A • z = ∑ a, ∑ b, (A a b • (1 : Matrix (Fin n) (Fin n) R)) • Matrix.single a b (1 : R) • z := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Finset.sum_smul, sb_hs A, mul_smul]

theorem sb_cent
    (hc : ∀ (c : R) (m : M), (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
      op (c • (1 : Matrix (Fin n) (Fin n) R)) • m)
    (y : M) (hy : ∀ a b : Fin n, Matrix.single a b (1 : R) • y = op (Matrix.single a b (1 : R)) • y)
    (A : Matrix (Fin n) (Fin n) R) : A • y = op A • y := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [Finset.sum_smul, Finset.op_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc Matrix.single a b (A a b) • y
      = (A a b • (1 : Matrix (Fin n) (Fin n) R)) • (Matrix.single a b (1 : R) • y) := by
        rw [sb_hs A a b, mul_smul]
    _ = (A a b • (1 : Matrix (Fin n) (Fin n) R)) • (op (Matrix.single a b (1 : R)) • y) := by
        rw [hy]
    _ = op (A a b • (1 : Matrix (Fin n) (Fin n) R)) • (op (Matrix.single a b (1 : R)) • y) := by
        rw [hc]
    _ = op (Matrix.single a b (A a b)) • y := by
        rw [sb_ht A a b, op_mul, mul_smul]

theorem sb_ext_basis (x : M) (i j a b : Fin n) :
    Matrix.single a b (1 : R) • moritaExtract (R := R) x i j =
      op (Matrix.single a b (1 : R)) • moritaExtract (R := R) x i j := by
  simp only [moritaExtract, Finset.smul_sum, sb_ll]
  simp only [← smul_comm _ (op (Matrix.single a b (1 : R))), sb_rr]
  simp [smul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem sb_be (x : M) : moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  simp only [moritaBuild, moritaExtract, Finset.smul_sum, sb_ll, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, sb_one, op_one, one_smul]

theorem sb_Eb (Y : Matrix (Fin n) (Fin n) M) (k i : Fin n) :
    Matrix.single k i (1 : R) • moritaBuild (R := R) Y = ∑ b, Matrix.single k b (1 : R) • Y i b := by
  unfold moritaBuild
  rw [Finset.smul_sum, Finset.sum_eq_single i]
  · simp [Finset.smul_sum, sb_ll]
  · intro a _ ha
    simp [Finset.smul_sum, sb_ll, Ne.symm ha]
  · simp

theorem sb_opb (A : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin n) (Fin n) M) :
    op A • moritaBuild (R := R) Y = moritaBuild (R := R) (fun a b => op A • Y a b) := by
  unfold moritaBuild
  simp only [Finset.smul_sum, ← smul_comm _ (op A)]

theorem sb_Eop (A : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin n) (Fin n) M) (k i : Fin n) :
    Matrix.single k i (1 : R) • op A • moritaBuild (R := R) Y =
      ∑ b, Matrix.single k b (1 : R) • op A • Y i b := by
  unfold moritaBuild
  simp only [Finset.smul_sum, ← smul_comm _ (op A)]
  rw [Finset.sum_eq_single i]
  · simp [sb_ll]
  · intro a _ ha
    simp [sb_ll, Ne.symm ha]
  · simp

theorem sb_eb (Y : Matrix (Fin n) (Fin n) M)
    (hY : ∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R), A • Y i j = op A • Y i j) :
    moritaExtract (R := R) (moritaBuild (R := R) Y) = Y := by
  ext i j
  simp only [moritaExtract, sb_Eop, ← hY, sb_ll, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [← Finset.sum_smul, sb_one, one_smul]

theorem sb_A (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (z : M) :
    A • Matrix.single i j (1 : R) • z =
      ∑ a, (A a i • (1 : Matrix (Fin n) (Fin n) R)) • Matrix.single a j (1 : R) • z := by
  rw [sb_Az A]
  simp only [sb_ll, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sb_left (Y : Matrix (Fin n) (Fin n) M) (A : Matrix (Fin n) (Fin n) R) :
    A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j =>
        ∑ k : Fin n, (A i k • (1 : Matrix (Fin n) (Fin n) R)) • Y k j) := by
  unfold moritaBuild
  simp only [Finset.smul_sum]
  simp only [sb_A A, sb_sc]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]

theorem sb_EA (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (z : M) :
    Matrix.single i j (1 : R) • A • z =
      ∑ b, (A j b • (1 : Matrix (Fin n) (Fin n) R)) • Matrix.single i b (1 : R) • z := by
  rw [sb_Az A, Finset.smul_sum, Finset.sum_eq_single j]
  · simp [Finset.smul_sum, sb_sc, sb_ll]
  · intro a _ ha
    simp [Finset.smul_sum, sb_sc, sb_ll, Ne.symm ha]
  · simp

theorem sb_right (Y : Matrix (Fin n) (Fin n) M)
    (hY : ∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R), A • Y i j = op A • Y i j)
    (A : Matrix (Fin n) (Fin n) R) :
    op A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j =>
        ∑ k : Fin n, (A k j • (1 : Matrix (Fin n) (Fin n) R)) • Y i k) := by
  rw [sb_opb]
  unfold moritaBuild
  simp only [← hY, sb_EA A]
  simp only [Finset.smul_sum, sb_sc]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]

end P3

theorem sb_main : type_of% @OMA.S_mo_501818.main := by
  refine ⟨fun {A} _ => ⟨sb_iso, fun α => sb_iso _ α, ⟨sb_inner_refl, sb_inner_trans,
    sb_inner_symm, sb_inner_conj⟩, sb_center, sb_center_inner⟩,
    fun n hn A => sb_center_mat n hn A, ?_⟩
  intro R M _ _ n _ _ _ hc
  exact ⟨fun x i j A => sb_cent hc _ (sb_ext_basis x i j) A, sb_be,
    fun Y hY => ⟨sb_eb Y hY, sb_left Y, sb_right Y hY⟩⟩

end OMA.S_mo_501818

theorem OMA.solution : type_of% @OMA.S_mo_501818.main := OMA.S_mo_501818.sb_main
