-- Upstream: statements/mo-512332.lean (declaration OMA.S_mo_512332.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_512332
import Mathlib

open OMA.S_mo_512332

namespace OMA.Aux_mo_512332

open Module

/-- The diagonal endomorphism with entries `c`. -/
noncomputable def diagLin (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] EndSpace n where
  toFun c := ContinuousLinearMap.pi (fun i => c i • ContinuousLinearMap.proj i)
  map_add' c d := ContinuousLinearMap.ext fun v => funext fun i => by simp [add_mul]
  map_smul' a c := ContinuousLinearMap.ext fun v => funext fun i => by simp [mul_assoc]

noncomputable def diagCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EndSpace n :=
  LinearMap.toContinuousLinearMap (diagLin n)

theorem diagCLM_apply (n : ℕ) (c v : Fin n → ℝ) (i : Fin n) :
    diagCLM n c v i = c i * v i := by
  simp [diagCLM, diagLin]

theorem finrank_ker_diag (n : ℕ) (c : Fin n → ℝ) :
    finrank ℝ (Hzero (diagCLM n c)) = Fintype.card {i : Fin n // c i = 0} := by
  classical
  have e : (diagCLM n c).toLinearMap = Matrix.toLin' (Matrix.diagonal c) := by
    apply LinearMap.ext; intro v; funext i
    simp [diagCLM_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h1 := LinearMap.finrank_range_add_finrank_ker (diagCLM n c).toLinearMap
  have h2 : finrank ℝ (LinearMap.range (diagCLM n c).toLinearMap) =
      Fintype.card {i : Fin n // c i ≠ 0} := by
    rw [e, ← Matrix.rank_diagonal c]
    rfl
  have h3 := Fintype.card_subtype_compl (fun i : Fin n => c i = 0)
  have h5 : Fintype.card {i : Fin n // c i ≠ 0} = Fintype.card {i : Fin n // ¬ c i = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun i => Iff.rfl))
  simp only [finrank_fin_fun] at h1
  simp only [Fintype.card_fin] at h3
  have h4 : Fintype.card {i : Fin n // c i = 0} ≤ n := by
    have := Fintype.card_subtype_le (fun i : Fin n => c i = 0)
    simpa using this
  show finrank ℝ (LinearMap.ker (diagCLM n c).toLinearMap) = _
  omega

theorem card_lt (n m : ℕ) (hm : m ≤ n) : Fintype.card {i : Fin n // (i : ℕ) < m} = m := by
  rw [Fintype.card_congr (show {i : Fin n // (i : ℕ) < m} ≃ Fin m from
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun j => ⟨⟨j.1, by omega⟩, j.2⟩
      left_inv := fun i => rfl
      right_inv := fun j => rfl })]
  simp

end OMA.Aux_mo_512332

open scoped Manifold ContDiff in
open OMA.Aux_mo_512332 Module Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_512332.main := by
  intro E H M _ _ _ _ I _ _ _ _ _
  constructor
  · intro n k
    constructor
    · rintro ⟨D, hD, hk⟩
      constructor
      · intro x
        rw [← hk x]
        have := Submodule.finrank_le (Hzero (D x))
        simpa using this
      · intro x m hm
        have hDc : Continuous D := hD.continuous
        set r := finrank ℝ (LinearMap.range (D x).toLinearMap) with hr
        let b := Module.finBasis ℝ (LinearMap.range (D x).toLinearMap)
        have hv : ∀ i, ∃ v, D x v = (b i : Fin n → ℝ) := fun i => (b i).2
        choose v hv using hv
        let w : M → (Fin (finrank ℝ (LinearMap.range (D x).toLinearMap)) → (Fin n → ℝ)) :=
          fun y i => D y (v i)
        have hw : Continuous w :=
          continuous_pi fun i => hDc.clm_apply continuous_const
        have hlin : LinearIndependent ℝ (w x) := by
          have := b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
          have hwx : w x = (Submodule.subtype _) ∘ b := funext fun i => by simp [w, hv]
          rw [hwx]; exact this
        have hev := hw.continuousAt.eventually_mem
          (isOpen_setOfPred_linearIndependent.mem_nhds hlin)
        filter_upwards [hev] with y hy
        have hy' : LinearIndependent ℝ (w y) := hy
        have hspan : Submodule.span ℝ (Set.range (w y)) ≤ LinearMap.range (D y).toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨v i, rfl⟩
        have hle := Submodule.finrank_mono hspan
        rw [finrank_span_eq_card hy', Fintype.card_fin] at hle
        have e1 := LinearMap.finrank_range_add_finrank_ker (D x).toLinearMap
        have e2 := LinearMap.finrank_range_add_finrank_ker (D y).toLinearMap
        have ex := hk x
        have ey := hk y
        simp only [Hzero] at ex ey
        omega
    · rintro ⟨hkn, husc⟩
      have hU : ∀ j : Fin n, IsOpen {x : M | k x ≤ j} := by
        intro j
        rw [isOpen_iff_mem_nhds]
        intro x hx
        have := husc x (j + 1) (by simp only [mem_setOf_eq] at hx; omega)
        filter_upwards [this] with y hy
        show k y ≤ j
        omega
      have hf : ∀ j : Fin n, ∃ f : M → ℝ, Function.support f = {x : M | k x ≤ j} ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, 0 ≤ f x :=
        fun j => (hU j).exists_contMDiff_support_eq (I := I) (n := (⊤ : ℕ∞))
      choose f hfs hfd _ using hf
      refine ⟨fun x => diagCLM n (fun i => f i x), ?_, ?_⟩
      · exact (diagCLM n).contDiff.contMDiff.comp (contMDiff_pi_space.2 fun i => hfd i)
      · intro x
        rw [finrank_ker_diag]
        have e : ∀ i : Fin n, f i x = 0 ↔ (i : ℕ) < k x := by
          intro i
          rw [← Function.notMem_support, hfs i]
          simp only [mem_setOf_eq, not_le]
        rw [Fintype.card_congr (Equiv.subtypeEquivRight e)]
        exact card_lt n (k x) (hkn x)
  · intro C hC hCo
    have hUo : IsOpen Cᶜ := hC.isOpen_compl
    obtain ⟨f, hfs, hfd, _⟩ := hUo.exists_contMDiff_support_eq (I := I) (n := (⊤ : ℕ∞))
    have hf0 : ∀ x, f x = 0 ↔ x ∈ C := by
      intro x
      rw [← Function.notMem_support, hfs]
      simp
    refine ⟨fun x => diagCLM 1 (fun _ => f x), ?_, ?_, ?_, ?_⟩
    · exact (diagCLM 1).contDiff.contMDiff.comp (contMDiff_pi_space.2 fun _ => hfd)
    · intro x hx
      rw [finrank_ker_diag]
      have h0 : f x = 0 := (hf0 x).2 hx
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, h0⟩, fun ⟨i, _⟩ => Subtype.ext (Subsingleton.elim _ _)⟩
    · intro x hx
      rw [finrank_ker_diag]
      have h0 : f x ≠ 0 := fun h => hx ((hf0 x).1 h)
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => h0 h⟩
    · intro hloc
      obtain ⟨x, hxC, hxn⟩ : ∃ x ∈ C, ¬ C ∈ 𝓝 x := by
        by_contra hcon
        push_neg at hcon
        exact hCo (isOpen_iff_mem_nhds.2 hcon)
      have hfreq : ∃ᶠ y in 𝓝 x, y ∉ C := by
        exact Filter.not_eventually.mp hxn
      obtain ⟨y, hyC, ⟨e⟩⟩ := (hfreq.and_eventually (hloc x)).exists
      have h1 := e.finrank_eq
      rw [finrank_ker_diag, finrank_ker_diag] at h1
      beta_reduce at h1
      have hy0 : f y ≠ 0 := fun h => hyC ((hf0 y).1 h)
      have hx0 : f x = 0 := (hf0 x).2 hxC
      have c1 : Fintype.card {i : Fin 1 // f y = 0} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => hy0 h⟩
      have c2 : Fintype.card {i : Fin 1 // f x = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, hx0⟩, fun ⟨i, _⟩ => Subtype.ext (Subsingleton.elim _ _)⟩
      omega
