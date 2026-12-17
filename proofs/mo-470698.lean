-- Upstream: statements/mo-470698.lean (declaration OMA.S_mo_470698.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_470698
import Mathlib

open OMA.S_mo_470698

namespace OMA.H470698

lemma alt_expand {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (k : Fin n → ℤ) :
    alternant x (fun i => k i + (i.val : ℤ)) =
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        fourierMonomial x (k ∘ σ.symm) * ∏ i, x (σ i) ^ (i.val) := by
  unfold alternant fourierMonomial
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, mul_assoc]
  congr 1
  simp only [Matrix.of_apply]
  simp_rw [zpow_add₀ (hx _), Finset.prod_mul_distrib, zpow_natCast]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => x i ^ (k ∘ σ.symm) i)]
  simp

lemma vdm_expand {n : ℕ} (x : Fin n → ℂ) :
    (Matrix.vandermonde x).det =
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.vandermonde_apply]

lemma partA {n : ℕ} (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), c (k ∘ σ) = c k)
    (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (f : ℂ)
    (hf : HasSum (fun k => c k * fourierMonomial x k) f) :
    HasSum (fun k => c k * alternant x (fun i => k i + (i.val : ℤ)))
      (f * (Matrix.vandermonde x).det) := by
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      HasSum (fun k => c k * fourierMonomial x (k ∘ σ.symm)) f := by
    intro σ
    let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
      ⟨fun k => k ∘ σ.symm, fun k => k ∘ σ, fun k => by funext i; simp,
        fun k => by funext i; simp⟩
    have := (e.hasSum_iff (f := fun k => c k * fourierMonomial x k)).mpr hf
    convert this using 2 with k
    show c k * fourierMonomial x (k ∘ σ.symm) = c (k ∘ σ.symm) * fourierMonomial x (k ∘ σ.symm)
    rw [hc k σ.symm]
  have := hasSum_sum (s := Finset.univ) fun σ _ => (hσ σ).mul_right
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val))
  have e1 : (fun k => c k * alternant x (fun i => k i + (i.val : ℤ))) = fun k =>
      ∑ σ : Equiv.Perm (Fin n), c k * fourierMonomial x (k ∘ σ.symm) *
        ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val)) := by
    funext k
    rw [alt_expand x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have e2 : f * (Matrix.vandermonde x).det = ∑ σ : Equiv.Perm (Fin n),
      f * ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val)) := by
    rw [vdm_expand, Finset.mul_sum]
  rw [e1, e2]
  exact this

lemma chain {n : ℕ} (s : Fin n → ℤ) (hs : StrictMono s) :
    ∀ j : ℕ, ∀ a : Fin n, (h : a.val + j < n) → s a + j ≤ s ⟨a.val + j, h⟩ := by
  intro j
  induction j with
  | zero => intro a h; simp
  | succ j ih =>
    intro a h
    have h1 := ih a (by omega)
    have h2 : s ⟨a.val + j, by omega⟩ < s ⟨a.val + (j + 1), h⟩ :=
      hs (Fin.mk_lt_mk.mpr (by omega))
    push_cast
    omega

lemma mono_gap {n : ℕ} (s : Fin n → ℤ) (hs : StrictMono s) (a b : Fin n) (hab : a ≤ b) :
    s a + ((b.val : ℤ) - a.val) ≤ s b := by
  have := chain s hs (b.val - a.val) a (by omega)
  have e : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b := Fin.ext (by simp; omega)
  rw [e] at this
  have hle : a.val ≤ b.val := hab
  push_cast [hle] at this
  linarith

end OMA.H470698

theorem OMA.solution : type_of% @OMA.S_mo_470698.main := by
  refine ⟨fun n c hc x hx f hf => ⟨OMA.H470698.partA c hc x hx f hf, fun hinj => ?_⟩,
    fun n d => ⟨fun hd x => ?_, fun hd => ?_⟩⟩
  · have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    have := (OMA.H470698.partA c hc x hx f hf).div_const (Matrix.vandermonde x).det
    rw [mul_div_cancel_right₀ _ hV] at this
    have e : (fun k => c k * (alternant x (fun i => k i + (i.val : ℤ)) /
        (Matrix.vandermonde x).det)) = fun k => c k * alternant x (fun i => k i + (i.val : ℤ)) /
        (Matrix.vandermonde x).det := funext fun k => (mul_div_assoc _ _ _).symm
    rw [e]
    exact this
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, d i = d j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hd fun i j hij => h i j hij
    exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, fun i => i.elim0, 1, fun a => a.elim0, fun i => i.elim0, fun x _ _ => ?_⟩
      simp [alternant, schur]
    · set τ := Tuple.sort d
      set sd : Fin n → ℤ := d ∘ τ with hsd
      have hs : StrictMono sd :=
        (Tuple.monotone_sort d).strictMono_of_injective (hd.comp τ.injective)
      set z : Fin n := ⟨0, hn⟩
      set m := sd z
      have hge : ∀ l : Fin n, m + (l.val : ℤ) ≤ sd l := by
        intro l
        have := OMA.H470698.mono_gap sd hs z l (Fin.mk_le_mk.mpr (Nat.zero_le _))
        simpa [z] using this
      set parts : Fin n → ℕ := fun l => (sd l - m - l.val).toNat with hpdef
      have hparts : ∀ l, (parts l : ℤ) = sd l - m - l.val := fun l =>
        Int.toNat_of_nonneg (by linarith [hge l])
      have hd' : ∀ i, d i = m + (parts (τ.symm i) : ℤ) + ((τ.symm i).val : ℤ) := by
        intro i
        rw [hparts]
        simp [hsd]
        ring
      refine ⟨m, parts, τ.symm, fun a b hab => ?_, hd', fun x hx _ => ?_⟩
      · have := OMA.H470698.mono_gap sd hs a b hab
        have h1 := hparts a
        have h2 := hparts b
        omega
      · have key : alternant x d = (((Equiv.Perm.sign τ.symm : ℤˣ) : ℤ) : ℂ) * (∏ i, x i) ^ m *
            alternant x (fun i => (parts i : ℤ) + (i.val : ℤ)) := by
          have hM : (Matrix.of fun i j => x i ^ d j) = Matrix.of fun i j => x i ^ m *
              ((Matrix.of fun i j => x i ^ ((parts j : ℤ) + (j.val : ℤ))).submatrix id τ.symm) i j := by
            ext i j
            simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
            rw [hd' j, add_assoc, zpow_add₀ (hx i)]
          unfold alternant
          rw [hM, Matrix.det_mul_column, Matrix.det_permute', Finset.prod_zpow]
          push_cast
          ring
        rw [schur, key, mul_div_assoc]
