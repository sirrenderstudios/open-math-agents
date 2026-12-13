-- Upstream: statements/mo-369217.lean (declaration OMA.S_mo_369217.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_369217
import Mathlib

open OMA.S_mo_369217

namespace OMA.Aux369217

theorem lc_const {G k : Type} [Group G] (c : k) : IsLocallyConstant (fun _ : G => c) :=
  ⟨⊤, ⟨fun _ _ _ => Subgroup.mem_top _⟩, inferInstance, fun _ _ _ => rfl⟩

theorem lc_inf {G k : Type} [Group G] {f g : G → k} (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) :
    ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧ (∀ x n, n ∈ N → f (x * n) = f x) ∧
      (∀ x n, n ∈ N → g (x * n) = g x) := by
  obtain ⟨N1, hn1, hf1, h1⟩ := hf
  obtain ⟨N2, hn2, hf2, h2⟩ := hg
  refine ⟨N1 ⊓ N2, ⟨fun n hn x => Subgroup.mem_inf.2
    ⟨hn1.conj_mem n (Subgroup.mem_inf.1 hn).1 x, hn2.conj_mem n (Subgroup.mem_inf.1 hn).2 x⟩⟩,
    ?_, fun x n hn => h1 x n (Subgroup.mem_inf.1 hn).1, fun x n hn => h2 x n (Subgroup.mem_inf.1 hn).2⟩
  have i1 : N1.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have i2 : N2.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  haveI : (N1 ⊓ N2).FiniteIndex := ⟨Subgroup.index_inf_ne_zero i1 i2⟩
  exact Subgroup.finite_quotient_of_finiteIndex

theorem lc_left {G k : Type} [Group G] (h : G) (f : G → k) (hf : IsLocallyConstant f) :
    IsLocallyConstant (leftReg h f) := by
  obtain ⟨N, hn, hfin, hN⟩ := hf
  refine ⟨N, hn, hfin, fun g n hm => ?_⟩
  show f (h⁻¹ * (g * n)) = f (h⁻¹ * g)
  rw [← mul_assoc, hN _ n hm]

theorem lc_right {G k : Type} [Group G] (h : G) (f : G → k) (hf : IsLocallyConstant f) :
    IsLocallyConstant (rightReg h f) := by
  obtain ⟨N, hn, hfin, hN⟩ := hf
  refine ⟨N, hn, hfin, fun g n hm => ?_⟩
  show f (g * n * h) = f (g * h)
  have hc : h⁻¹ * n * h ∈ N := by
    have := hn.conj_mem n hm h⁻¹
    simpa using this
  have : g * n * h = g * h * (h⁻¹ * n * h) := by group
  rw [this, hN _ _ hc]

theorem sum_pi {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    (π : Q₂ →* Q₁) (hπ : Function.Surjective π) :
    ∃ K : ℕ, 0 < K ∧ ∀ F : Q₁ → k, ∑ y : Q₂, F (π y) = (K : k) * ∑ z : Q₁, F z := by
  classical
  have fib : ∀ z : Q₁, (Finset.univ.filter (fun y : Q₂ => π y = z)).card =
      (Finset.univ.filter (fun y : Q₂ => π y = 1)).card := by
    intro z
    obtain ⟨y0, rfl⟩ := hπ z
    refine Finset.card_bij (fun y _ => y0⁻¹ * y) ?_ ?_ ?_
    · intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      simp [hy']
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      exact ⟨y0 * b, by simp [hb'], by simp⟩
  refine ⟨(Finset.univ.filter (fun y : Q₂ => π y = 1)).card,
    Finset.card_pos.2 ⟨1, by simp⟩, fun F => ?_⟩
  rw [← Finset.sum_fiberwise Finset.univ π (fun y => F (π y)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have : ∀ y ∈ Finset.univ.filter (fun y : Q₂ => π y = z), F (π y) = F z := by
    intro y hy
    rw [(Finset.mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, fib z, nsmul_eq_mul]

theorem haar_inf {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (f : Q₁ → k) :
    haarAvg (f ∘ π) = haarAvg f := by
  obtain ⟨K, hK, hs⟩ := sum_pi (k := k) π hπ
  have hc : (Fintype.card Q₂ : k) = (K : k) * (Fintype.card Q₁ : k) := by
    have := hs (fun _ => 1)
    simpa using this
  have hK' : (K : k) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact_mod_cast this
  show (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f (π y) = (Fintype.card Q₁ : k)⁻¹ * ∑ z : Q₁, f z
  rw [hs f, hc, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hK']

theorem card_ne {Q k : Type} [Group Q] [Fintype Q] [Field k] [CharZero k] :
    (Fintype.card Q : k) ≠ 0 := by
  have : Fintype.card Q ≠ 0 := Fintype.card_ne_zero
  exact_mod_cast this

section conv

variable {Q k : Type} [Group Q] [Fintype Q] [Field k]

theorem conv_assoc (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  funext x
  simp only [groupConv]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  refine Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ ?_
  intro y
  simp [mul_assoc]
  ring

theorem conv_left (h : Q) (f₁ f₂ : Q → k) :
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ := by
  funext x
  simp only [leftReg, groupConv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro y
  simp [mul_assoc]

theorem conv_right (h : Q) (f₁ f₂ : Q → k) :
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) := by
  funext x
  simp [rightReg, groupConv, mul_assoc]

theorem conv_comm (f₁ f₂ : Q → k) (hc : IsClassFn f₁) :
    groupConv f₁ f₂ = groupConv f₂ f₁ := by
  funext x
  simp only [groupConv]
  congr 1
  refine Fintype.sum_equiv ((Equiv.inv Q).trans (Equiv.mulRight x)) _ _ ?_
  intro y
  have := hc x⁻¹ y
  simp only [inv_inv] at this
  have this' : f₁ (x⁻¹ * (y * x)) = f₁ y := by rw [← mul_assoc]; exact this
  simp [this', mul_assoc, mul_comm]

theorem conv_left_class (h : Q) (e f : Q → k) (hc : IsClassFn e) :
    leftReg h (groupConv e f) = groupConv e (leftReg h f) := by
  funext x
  simp only [leftReg, groupConv]
  congr 1
  refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ ?_
  intro y
  have hc' : e (h * (y * h⁻¹)) = e y := by rw [← mul_assoc]; exact hc h y
  simp [hc', mul_assoc]

theorem conv_scale_left (d : k) (f g : Q → k) :
    groupConv (plancherelIdem d f) g = plancherelIdem d (groupConv f g) := by
  funext x
  simp only [groupConv, plancherelIdem, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem conv_scale_right (d : k) (f g : Q → k) :
    groupConv f (plancherelIdem d g) = plancherelIdem d (groupConv f g) := by
  funext x
  simp only [groupConv, plancherelIdem, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem class_scale (d : k) (χ : Q → k) (hc : IsClassFn χ) : IsClassFn (plancherelIdem d χ) := by
  intro h x
  simp only [plancherelIdem, hc h x]

theorem p5 (d : k) (χ : Q → k) (hd : d ≠ 0) (hc : IsClassFn χ)
    (hχ : groupConv χ χ = d⁻¹ • χ) :
    groupConv (plancherelIdem d χ) (plancherelIdem d χ) = plancherelIdem d χ ∧
    (∀ f : Q → k, groupConv (plancherelIdem d χ) f = groupConv f (plancherelIdem d χ)) ∧
    (∀ (h : Q) (f : Q → k),
      leftReg h (groupConv (plancherelIdem d χ) f) =
        groupConv (plancherelIdem d χ) (leftReg h f) ∧
      rightReg h (groupConv (plancherelIdem d χ) f) =
        groupConv (plancherelIdem d χ) (rightReg h f)) ∧
    (∀ (d' : k) (ψ : Q → k), groupConv χ ψ = 0 →
      groupConv (plancherelIdem d χ) (plancherelIdem d' ψ) = 0) := by
  refine ⟨?_, fun f => conv_comm _ _ (class_scale d χ hc),
    fun h f => ⟨conv_left_class h _ _ (class_scale d χ hc), conv_right h _ _⟩, ?_⟩
  · rw [conv_scale_left, conv_scale_right, hχ]
    funext x
    simp only [plancherelIdem, Pi.smul_apply, smul_eq_mul]
    field_simp
  · intro d' ψ h0
    rw [conv_scale_left, conv_scale_right, h0]
    funext x
    simp [plancherelIdem]

end conv

section unit

variable {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]

theorem unit_left (f : Q → k) : groupConv convUnit f = f := by
  funext x
  have hne : (Fintype.card Q : k) ≠ 0 := card_ne
  simp [groupConv, convUnit, hne]

theorem unit_right (f : Q → k) : groupConv f convUnit = f := by
  funext x
  have hne : (Fintype.card Q : k) ≠ 0 := card_ne
  simp [groupConv, convUnit, inv_mul_eq_one]
  field_simp

theorem p6 {ι : Type} [Fintype ι] (d : ι → k) (χ : ι → Q → k)
    (H : (∑ i : ι, plancherelIdem (d i) (χ i)) = convUnit) :
    (∀ f : Q → k, f 1 = ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹)) ∧
    ((∀ i : ι, χ i 1 = d i) → (∑ i : ι, d i * d i) = (Fintype.card Q : k)) := by
  have hne : (Fintype.card Q : k) ≠ 0 := card_ne
  have Hy : ∀ y : Q, ∑ i : ι, d i * χ i y = convUnit y := by
    intro y
    have := congrFun H y
    simpa [plancherelIdem, Finset.sum_apply] using this
  constructor
  · intro f
    have e : ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹) =
        (Fintype.card Q : k)⁻¹ * ∑ y : Q, (∑ i : ι, d i * χ i y) * f y⁻¹ := by
      simp only [haarAvg, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e]
    simp only [Hy]
    simp [convUnit, hne]
  · intro hχ
    have := Hy 1
    simp only [convUnit, if_true] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    rw [hχ i]

end unit

theorem p7a {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂] [Field k]
    [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (f₁ f₂ : Q₁ → k) :
    groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π := by
  funext x
  show (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f₁ (π y) * f₂ (π (y⁻¹ * x)) =
    (Fintype.card Q₁ : k)⁻¹ * ∑ z : Q₁, f₁ z * f₂ (z⁻¹ * π x)
  have := haar_inf π hπ (fun z => f₁ z * f₂ (z⁻¹ * π x))
  simp only [haarAvg, Function.comp] at this
  rw [← this]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp

theorem p3 {Q k : Type} [Group Q] [Fintype Q] [Field k] [CharZero k] (h : Q) (f : Q → k) :
    haarAvg (fun _ : Q => (1 : k)) = 1 ∧
    haarAvg (leftReg h f) = haarAvg f ∧
    haarAvg (rightReg h f) = haarAvg f ∧
    haarAvg (fun x : Q => f x⁻¹) = haarAvg f := by
  have hne : (Fintype.card Q : k) ≠ 0 := card_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [haarAvg, hne]
  · simp only [haarAvg, leftReg]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun _ => rfl)
  · simp only [haarAvg, rightReg]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  · simp only [haarAvg]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv Q) _ _ (fun _ => rfl)

theorem p1 (G k : Type) [Group G] [Field k] :
    (∃ S : Subalgebra k (G → k), ∀ f : G → k, f ∈ S ↔ IsLocallyConstant f) ∧
    (∀ (h : G) (f : G → k), IsLocallyConstant f →
      IsLocallyConstant (leftReg h f) ∧ IsLocallyConstant (rightReg h f)) ∧
    (∀ (x y : G) (f : G → k),
      leftReg x (rightReg y f) = rightReg y (leftReg x f) ∧
      leftReg (x * y) f = leftReg x (leftReg y f) ∧
      rightReg (x * y) f = rightReg x (rightReg y f)) := by
  refine ⟨⟨{ carrier := {f | IsLocallyConstant f}
             mul_mem' := ?_
             one_mem' := lc_const 1
             add_mem' := ?_
             zero_mem' := lc_const 0
             algebraMap_mem' := ?_ }, fun f => Iff.rfl⟩,
    fun h f hf => ⟨lc_left h f hf, lc_right h f hf⟩, fun x y f => ⟨?_, ?_, ?_⟩⟩
  · intro f g hf hg
    obtain ⟨N, a, b, c, d⟩ := lc_inf hf hg
    exact ⟨N, a, b, fun x n hn => by simp [Pi.mul_apply, c x n hn, d x n hn]⟩
  · intro f g hf hg
    obtain ⟨N, a, b, c, d⟩ := lc_inf hf hg
    exact ⟨N, a, b, fun x n hn => by simp [Pi.add_apply, c x n hn, d x n hn]⟩
  · intro r
    exact ⟨⊤, ⟨fun _ _ _ => Subgroup.mem_top _⟩, inferInstance, fun _ _ _ => by simp⟩
  · funext g
    simp [leftReg, rightReg, mul_assoc]
  · funext g
    simp [leftReg, mul_assoc]
  · funext g
    simp [rightReg, mul_assoc]

end OMA.Aux369217

open OMA.Aux369217

theorem OMA.solution : type_of% @OMA.S_mo_369217.main := by
  refine ⟨fun G k _ _ => p1 G k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ f
    exact haar_inf π hπ f
  · intro Q k _ _ _ _ h f
    exact p3 h f
  · intro Q k _ _ _ _ _ h f₁ f₂ f₃
    exact ⟨conv_assoc f₁ f₂ f₃, unit_left f₁, unit_right f₁, conv_left h f₁ f₂,
      conv_right h f₁ f₂, fun hc => conv_comm f₁ f₂ hc⟩
  · intro Q k _ _ _ d χ hd hc hχ
    exact p5 d χ hd hc hχ
  · intro Q k ι _ _ _ _ _ _ d χ H
    exact p6 d χ H
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ
    refine ⟨fun f₁ f₂ => p7a π hπ f₁ f₂, fun d χ h => ⟨?_, by simp⟩⟩
    show groupConv ((plancherelIdem d χ) ∘ π) ((plancherelIdem d χ) ∘ π) = (plancherelIdem d χ) ∘ π
    rw [p7a π hπ, h]
