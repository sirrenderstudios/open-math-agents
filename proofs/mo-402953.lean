-- Upstream: statements/mo-402953.lean (declaration OMA.S_mo_402953.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_402953
import Mathlib

open OMA.S_mo_402953

theorem OMA.aux1 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (i j k : I) :
    fMul F (fBasis (K := K) i) (fBasis j) k = (F.coeff i j k : K) := by
  simp [fMul, fBasis]

theorem OMA.aux2 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I) (a b c : I) :
    F.coeff a b (F.dual c) = F.coeff b c (F.dual a) := by
  have h := F.assoc a b c F.unit
  have e : ∀ r, (a = F.dual r) ↔ (r = F.dual a) := fun r =>
    ⟨fun h => by rw [h, F.dual_dual], fun h => by rw [h, F.dual_dual]⟩
  simp only [F.frobenius_unit, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

theorem OMA.aux3 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I) (i k : I) :
    ∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff i j k =
      ∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff j i k := by
  calc ∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff i j k
      = ∑ r : I, ∑ j : I, F.coeff r (F.dual r) j * F.coeff i j k := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ r : I, ∑ s : I, F.coeff i r s * F.coeff s (F.dual r) k :=
        Finset.sum_congr rfl (fun r _ => (F.assoc i r (F.dual r) k).symm)
    _ = ∑ s : I, ∑ r : I, F.coeff i r s * F.coeff s (F.dual r) k := Finset.sum_comm
    _ = ∑ s : I, ∑ t : I, F.coeff (F.dual s) i t * F.coeff s t k := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        have e : ∀ r, F.coeff i r s = F.coeff (F.dual s) i (F.dual r) := fun r => by
          have h := OMA.aux2 F (F.dual s) i r
          rw [F.dual_dual] at h
          exact h.symm
        calc ∑ r : I, F.coeff i r s * F.coeff s (F.dual r) k
            = ∑ r : I, F.coeff (F.dual s) i (F.dual r) * F.coeff s (F.dual r) k :=
              Finset.sum_congr rfl (fun r _ => by rw [e r])
          _ = ∑ t : I, F.coeff (F.dual s) i t * F.coeff s t k :=
              Equiv.sum_comp (Function.Involutive.toPerm F.dual F.dual_dual)
                (fun t => F.coeff (F.dual s) i t * F.coeff s t k)
    _ = ∑ s : I, ∑ j : I, F.coeff s (F.dual s) j * F.coeff j i k :=
        Finset.sum_congr rfl (fun s _ => (F.assoc s (F.dual s) i k).symm)
    _ = ∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff j i k := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm

theorem OMA.aux4 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (k : I) :
    fCasimir F (K := K) k = ((∑ r : I, F.coeff r (F.dual r) k : ℕ) : K) := by
  unfold fCasimir
  simp only [OMA.aux1]
  push_cast
  rfl

theorem OMA.aux5 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (u e : I → K) :
    fTrace F (fMul F u e) = ∑ c : I, u (F.dual c) * e c := by
  unfold fTrace fMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [F.frobenius_unit]

theorem OMA.aux9 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (j : I) (w : I → K) (r : I) :
    fMul F (fBasis j) w r = ∑ b : I, w b * (F.coeff j b r : K) := by
  simp [fMul, fBasis]

theorem OMA.aux7 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (j : I) (w e : I → K) :
    fTrace F (fMul F (fMul F (fBasis j) w) e) = fMul F w e (F.dual j) := by
  rw [OMA.aux5]
  simp only [OMA.aux9]
  unfold fMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  rw [OMA.aux2 F j b c]
  ring

theorem OMA.aux6 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i) := by
  have key : ∀ j, E.idem (F.dual j) = χ.val j * fTrace F E.idem := by
    intro j
    have h := congrArg (fTrace F) (E.absorb_left (fBasis j))
    have h1 : fTrace F (fMul F (fBasis j) E.idem) = E.idem (F.dual j) := by
      unfold fTrace
      rw [OMA.aux9]
      rw [Finset.sum_eq_single (F.dual j)]
      · simp [F.frobenius_unit, F.dual_dual]
      · intro b _ hb
        have hne : ¬ j = F.dual b := fun h => hb (by rw [h, F.dual_dual])
        simp [F.frobenius_unit, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : fTrace F (fSmul (charEval F χ (fBasis j)) E.idem) = χ.val j * fTrace F E.idem := by
      simp [fTrace, fSmul, charEval, fBasis]
    rw [h1, h2] at h
    exact h
  have hS : fTrace F E.idem * ∑ i : I, χ.val i * χ.val (F.dual i) = 1 := by
    refine Eq.trans ?_ E.eval_eq_one
    unfold charEval
    rw [← Equiv.sum_comp (Function.Involutive.toPerm F.dual F.dual_dual)
      (fun i => E.idem i * χ.val i), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show _ = E.idem (F.dual j) * χ.val (F.dual j)
    rw [key j]; ring
  unfold formalCodegree1
  exact inv_eq_of_mul_eq_one_right hS

theorem OMA.aux10 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] {d : ℕ} (B : MatrixBlock F d (K := K)) :
    B.rho (fun _ => 0) = 0 := by
  have h := B.rho_smul 0 (fun _ => 0)
  have e : fSmul (0 : K) (fun _ : I => (0 : K)) = fun _ => 0 := funext fun k => zero_mul _
  rw [e, zero_smul] at h
  exact h

theorem OMA.aux11 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] {d : ℕ} (B : MatrixBlock F d (K := K)) (s : Finset I)
    (g : I → I → K) :
    B.rho (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, B.rho (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using OMA.aux10 F B
  | insert a s ha ih =>
    have e : (fun k => ∑ i ∈ insert a s, g i k) = fun k => g a k + ∑ i ∈ s, g i k :=
      funext fun k => Finset.sum_insert ha
    exact (congrArg B.rho e).trans ((B.rho_add (g a) (fun k => ∑ i ∈ s, g i k)).trans
      (by rw [ih, Finset.sum_insert ha]))

theorem OMA.aux13 {K : Type*} [Field K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K) (a b : Fin d) :
    Matrix.trace (A * Matrix.of (fun y x => if y = b ∧ x = a then (1 : K) else 0)) = A a b := by
  have h1 : ∀ x : Fin d, ∑ y : Fin d, A x y * (if y = b ∧ x = a then (1 : K) else 0) =
      if x = a then A a b else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, h1]
  simp

theorem OMA.aux14 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] {d : ℕ} (B : MatrixBlock F d (K := K)) :
    B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  -- expansion of rho in the basis
  have hexp : ∀ w : I → K, B.rho w = ∑ i : I, w i • B.rho (fBasis i) := by
    intro w
    have e : w = fun k => ∑ i : I, fSmul (w i) (fBasis i) k := by
      funext k; simp [fSmul, fBasis]
    calc B.rho w = B.rho (fun k => ∑ i : I, fSmul (w i) (fBasis i) k) := congrArg B.rho e
      _ = ∑ i : I, B.rho (fSmul (w i) (fBasis i)) := OMA.aux11 F B Finset.univ _
      _ = ∑ i : I, w i • B.rho (fBasis i) :=
          Finset.sum_congr rfl (fun i _ => B.rho_smul _ _)
  have H1 : ∀ (M : Matrix (Fin d) (Fin d) K) (j : I),
      B.codegree * B.sigma M (F.dual j) = Matrix.trace (B.rho (fBasis j) * M) := by
    intro M j
    have h := B.trace_formula (fMul F (fBasis j) (B.sigma M))
    rw [OMA.aux7, B.sigma_idem, B.rho_mul, B.rho_sigma] at h
    exact h
  have H2 : ∀ M : Matrix (Fin d) (Fin d) K,
      B.codegree • M = ∑ j : I, Matrix.trace (B.rho (fBasis j) * M) • B.rho (fBasis (F.dual j)) := by
    intro M
    have h := hexp (B.sigma M)
    rw [B.rho_sigma] at h
    have h' : B.codegree • M = B.codegree • ∑ i : I, B.sigma M i • B.rho (fBasis i) :=
      congrArg (fun X => B.codegree • X) h
    rw [h', Finset.smul_sum,
      ← Equiv.sum_comp (Function.Involutive.toPerm F.dual F.dual_dual)
        (fun i => B.codegree • B.sigma M i • B.rho (fBasis i))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show B.codegree • B.sigma M (F.dual j) • B.rho (fBasis (F.dual j)) = _
    rw [smul_smul, H1 M j]
  have H3 : ∀ a b c : Fin d, ∑ j : I, B.rho (fBasis j) a b * B.rho (fBasis (F.dual j)) b c =
      B.codegree * (if c = a then 1 else 0) := by
    intro a b c
    have h := congrFun (congrFun (H2 (Matrix.of (fun y x => if y = b ∧ x = a then (1 : K) else 0)))
      b) c
    simp only [OMA.aux13, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
      true_and] at h
    rw [← h]
  have hΩ : B.rho (fCasimir F) = ∑ i : I, B.rho (fBasis i) * B.rho (fBasis (F.dual i)) := by
    calc B.rho (fCasimir F)
        = ∑ i : I, B.rho (fMul F (fBasis i) (fBasis (F.dual i))) :=
          OMA.aux11 F B Finset.univ (fun i => fMul F (fBasis i) (fBasis (F.dual i)))
      _ = _ := Finset.sum_congr rfl (fun i _ => B.rho_mul _ _)
  rw [hΩ]
  ext a c
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [H3]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hac : a = c
  · subst hac; simp
  · have hca : ¬ c = a := fun h => hac h.symm
    simp [hac, hca]

theorem OMA.solution : type_of% @OMA.S_mo_402953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ F K _ x
    funext k
    unfold fMul
    simp only [OMA.aux4]
    calc ∑ i : I, ∑ j : I, x i * ((∑ r : I, F.coeff r (F.dual r) j : ℕ) : K) * (F.coeff i j k : K)
        = ∑ i : I, x i *
            ((∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff i j k : ℕ) : K) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ i : I, x i *
            ((∑ j : I, (∑ r : I, F.coeff r (F.dual r) j) * F.coeff j i k : ℕ) : K) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [OMA.aux3 F i k]
      _ = ∑ i : I, ∑ j : I, ((∑ r : I, F.coeff r (F.dual r) i : ℕ) : K) * x j *
            (F.coeff i j k : K) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
  · intro I _ _ F K _ χ E
    exact OMA.aux6 F χ E
  · intro I _ _ F χ E hstar
    have hS : ∑ i : I, χ.val i * χ.val (F.dual i) =
        ((∑ i : I, Complex.normSq (χ.val i) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hstar i]
      exact Complex.mul_conj (χ.val i)
    constructor
    · have h1 : (1 : ℝ) ≤ ∑ i : I, Complex.normSq (χ.val i) := by
        have h := Finset.single_le_sum (f := fun i => Complex.normSq (χ.val i))
          (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ F.unit)
        simpa [χ.unit_eq] using h
      linarith
    · rw [OMA.aux6, hS]
  · intro I _ _ F K _ d B
    exact OMA.aux14 F B
  · intro G _ _ _ K _ _
    constructor
    · funext k
      unfold fCasimir
      simp only [OMA.aux1]
      by_cases hk : k = 1
      · subst hk; simp [groupFusionDatum, fSmul, fBasis]
      · have hk' : ¬ (1 : G) = k := fun h => hk h.symm
        simp [groupFusionDatum, fSmul, fBasis, hk, hk']
    · show ((Fintype.card G : K)⁻¹)⁻¹ = _
      exact inv_inv _
