-- Upstream: statements/mo-344744.lean (declaration OMA.S_mo_344744.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_344744
import Mathlib

namespace OMA.P344744
open OMA.S_mo_344744

def F {g : Nat} (c : Fin g → ℤ) (u : Weight g) : ℤ := ∑ i, c i * u i

theorem F_add {g : Nat} (c : Fin g → ℤ) (u v : Weight g) : F c (addWeight u v) = F c u + F c v := by
  simp [F, addWeight, mul_add, Finset.sum_add_distrib]

theorem F_sub {g : Nat} (c : Fin g → ℤ) (u v : Weight g) : F c (subWeight u v) = F c u - F c v := by
  simp [F, subWeight, mul_sub, Finset.sum_sub_distrib]

theorem F_zero {g : Nat} (c : Fin g → ℤ) : F c (zeroWeight g) = 0 := by
  simp [F, zeroWeight]

theorem F_neg {g : Nat} (c : Fin g → ℤ) (u : Weight g) : F c (negWeight u) = - F c u := by
  simp [F, negWeight, Finset.sum_neg_distrib]

theorem F_basis {g : Nat} (c : Fin g → ℤ) (j : Fin g) : F c (basisWeight j) = c j := by
  simp [F, basisWeight]

def H {g : Nat} (u : Weight g) : ℤ := F (fun i : Fin g => (g : ℤ) - (i.val : ℤ)) u

theorem levi_H {g : Nat} {α : Weight g} (h : IsLeviPosRoot α) : 0 < H α := by
  obtain ⟨i, j, hij, rfl⟩ := h
  simp only [H, F_sub, F_basis]
  have : (i.val : ℤ) < j.val := by exact_mod_cast hij
  linarith

theorem siegel_H {g : Nat} {α : Weight g} (h : IsSiegelPosRoot α) : 0 < H α := by
  obtain ⟨i, j, _, rfl⟩ := h
  simp only [H, F_add, F_basis]
  have h1 : (i.val : ℤ) < g := by exact_mod_cast i.isLt
  have h2 : (j.val : ℤ) < g := by exact_mod_cast j.isLt
  linarith

theorem gcone_H {g : Nat} {δ : Weight g} (h : InGPosCone δ) : δ = zeroWeight g ∨ 0 < H δ := by
  induction h with
  | zero => exact Or.inl rfl
  | add _ hα ih =>
    right
    have hp : 0 < H _ := hα.elim levi_H siegel_H
    rw [H, F_add]
    rcases ih with rfl | h
    · rw [F_zero, zero_add]; exact hp
    · exact add_pos h hp

theorem gcone_S {g : Nat} {δ : Weight g} (h : InGPosCone δ) :
    ∃ n : ℤ, 0 ≤ n ∧ F (fun _ => (1 : ℤ)) δ = 2 * n := by
  induction h with
  | zero => exact ⟨0, le_refl _, by rw [F_zero]; rfl⟩
  | add _ hα ih =>
    obtain ⟨n, hn, e⟩ := ih
    rw [F_add, e]
    rcases hα with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
    · refine ⟨n, hn, ?_⟩
      rw [F_sub, F_basis, F_basis]; ring
    · refine ⟨n + 1, by omega, ?_⟩
      rw [F_add, F_basis, F_basis]; ring

theorem mcone_g {g : Nat} {δ : Weight g} (h : InMPosCone δ) : InGPosCone δ := by
  induction h with
  | zero => exact .zero
  | add _ hα ih => exact .add ih (Or.inl hα)

theorem add_zero_w {g : Nat} (α : Weight g) : addWeight (zeroWeight g) α = α := by
  funext i; simp [addWeight, zeroWeight]

theorem gcone_root {g : Nat} (α : Weight g) (h : IsGPosRoot α) : InGPosCone α := by
  have := InGPosCone.add InGPosCone.zero h
  rwa [add_zero_w] at this

theorem mcone_root {g : Nat} (α : Weight g) (h : IsLeviPosRoot α) : InMPosCone α := by
  have := InMPosCone.add InMPosCone.zero h
  rwa [add_zero_w] at this

theorem sub_self_w {g : Nat} (u : Weight g) : subWeight u u = zeroWeight g := by
  funext i; simp [subWeight, zeroWeight]

theorem revrev {g : Nat} (i : Fin g) : revFin (revFin i) = i := by
  apply Fin.ext; simp only [revFin]; have := i.isLt; omega

theorem rev_eq_iff {g : Nat} (m i : Fin g) : revFin m = i ↔ m = revFin i := by
  simp only [Fin.ext_iff, revFin]; have := i.isLt; have := m.isLt; omega

theorem dualdual {g : Nat} (u : Weight g) : dualWeight (dualWeight u) = u := by
  funext i; simp [dualWeight, revrev]

theorem dual_add {g : Nat} (u v : Weight g) :
    dualWeight (addWeight u v) = addWeight (dualWeight u) (dualWeight v) := by
  funext i; simp [dualWeight, addWeight]; ring

theorem dual_sub {g : Nat} (u v : Weight g) :
    dualWeight (subWeight u v) = subWeight (dualWeight u) (dualWeight v) := by
  funext i; simp [dualWeight, subWeight]; ring

theorem dual_zero {g : Nat} : dualWeight (zeroWeight g) = zeroWeight g := by
  funext i; simp [dualWeight, zeroWeight]

theorem levi_dual {g : Nat} {α : Weight g} (h : IsLeviPosRoot α) : IsLeviPosRoot (dualWeight α) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, ?_, ?_⟩
  · simp only [revFin]; have := j.isLt; omega
  · funext m
    simp only [dualWeight, subWeight, basisWeight, rev_eq_iff]
    split_ifs <;> simp

theorem mcone_dual {g : Nat} {δ : Weight g} (h : InMPosCone δ) : InMPosCone (dualWeight δ) := by
  induction h with
  | zero => rw [dual_zero]; exact .zero
  | add _ hα ih => rw [dual_add]; exact .add ih (levi_dual hα)

def rv {g : Nat} (β : Weight g) : Weight g := fun i => β (revFin i)

theorem siegel_rv {g : Nat} {β : Weight g} (h : IsSiegelPosRoot β) : IsSiegelPosRoot (rv β) := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨revFin j, revFin i, ?_, ?_⟩
  · simp only [revFin]; have := j.isLt; omega
  · funext m
    simp only [rv, addWeight, basisWeight, rev_eq_iff]
    split_ifs <;> simp

theorem rvrv {g : Nat} (β : Weight g) : rv (rv β) = β := by
  funext i; simp [rv, revrev]

def wRel (g : Nat) : WeylCg g := ⟨fun _ => false, revFin, revFin, revrev, revrev⟩

theorem wRel_act {g : Nat} (μ : Weight g) : weylAct (wRel g) μ = dualWeight μ := by
  funext i; simp [weylAct, wRel, dualWeight]

def wNeg (g : Nat) : WeylCg g := ⟨fun _ => false, id, id, fun _ => rfl, fun _ => rfl⟩

theorem wNeg_act {g : Nat} (μ : Weight g) : weylAct (wNeg g) μ = negWeight μ := by
  funext i; simp [weylAct, wNeg, negWeight]

theorem dualDom {g : Nat} {k : Weight g} (hk : IsMDominant k) : IsMDominant (dualWeight k) := by
  intro i j hij
  show -(k (revFin j)) ≤ -(k (revFin i))
  have := hk (revFin j) (revFin i) (by simp only [revFin]; have := j.isLt; omega)
  omega

theorem eqAux {g : Nat} (u v : Weight g) : ∀ (n : Nat) (h : n ≤ g),
    weightEqAux u v n h = true ↔ ∀ i : Fin g, i.val < n → u i = v i
  | 0, _ => by simp [weightEqAux]
  | n + 1, h => by
    rw [weightEqAux, Bool.and_eq_true, eqAux u v n (by omega), decide_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h1 i hi
      · have : i = ⟨n, h⟩ := Fin.ext hi
        subst this; exact h2
    · intro H
      exact ⟨fun i hi => H i (by omega), H _ (by simp)⟩

theorem eqb_iff {g : Nat} (u v : Weight g) : weightEqb u v = true ↔ u = v := by
  rw [weightEqb, eqAux]
  constructor
  · intro H; funext i; exact H i i.isLt
  · rintro rfl; simp

theorem le_sum_map {g : Nat} (cs : List (MConstituent g)) (f : MConstituent g → ℕ) (c : MConstituent g)
    (h : c ∈ cs) : f c ≤ (cs.map f).sum := by
  induction cs with
  | nil => simp at h
  | cons d rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem count_eq {g : Nat} (cs : List (MConstituent g)) (lam : Weight g)
    (H : ∀ c ∈ cs, 0 < c.mod.mult lam → c.hw = lam) :
    constituentCount cs lam = (cs.map (fun c => c.mod.mult lam)).sum := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [constituentCount, List.map_cons, List.sum_cons]
    rw [ih (fun d hd => H d (List.mem_cons_of_mem _ hd))]
    congr 1
    by_cases hw : c.hw = lam
    · rw [if_pos ((eqb_iff _ _).mpr hw)]
      have e : c.mod.mult c.hw = c.mod.mult lam := congrArg c.mod.mult hw
      rw [← e, c.mod.mult_highest]
    · have : weightEqb c.hw lam ≠ true := fun h => hw ((eqb_iff _ _).mp h)
      rw [if_neg this]
      by_contra hne
      exact hw (H c (List.mem_cons_self) (by omega))

theorem count_two {g : Nat} (cs : List (MConstituent g)) (a b : Weight g) (hab : a ≠ b) :
    constituentCount cs a + constituentCount cs b ≤ cs.length := by
  induction cs with
  | nil => simp [constituentCount]
  | cons c rest ih =>
    simp only [constituentCount, List.length_cons]
    have hn : ¬ (weightEqb c.hw a = true ∧ weightEqb c.hw b = true) := by
      rintro ⟨h1, h2⟩
      rw [eqb_iff] at h1 h2
      exact hab (h1.symm.trans h2)
    split_ifs with h1 h2 h2
    · exact absurd ⟨h1, h2⟩ hn
    · omega
    · omega
    · omega

section P2
variable {g : Nat} {k : Weight g} (V : GWeightModule g k)

theorem mult_dual (μ : Weight g) : V.mult (dualWeight μ) = V.mult μ := by
  rw [← wRel_act]; exact V.weyl_inv _ _

theorem mult_neg (μ : Weight g) : V.mult (negWeight μ) = V.mult μ := by
  rw [← wNeg_act]; exact V.weyl_inv _ _

theorem L1 (lam : Weight g) (hM : InMPosCone (subWeight lam k)) (hp : 0 < V.mult lam) : lam = k := by
  have h1 := gcone_H (mcone_g hM)
  have h2 := gcone_H (V.support_le lam hp)
  have e : H (subWeight k lam) = - H (subWeight lam k) := by
    simp only [H, F_sub]; ring
  rcases h2 with h2 | h2
  · funext i
    have := congrFun h2 i
    simp only [subWeight, zeroWeight] at this
    linarith
  · rcases h1 with h1 | h1
    · have h0 : H (subWeight lam k) = 0 := by rw [h1, H, F_zero]
      linarith
    · linarith

theorem leviZero (α : Weight g) (hα : IsLeviPosRoot α) : V.mult (addWeight k α) = 0 := by
  by_contra hne
  have hM : InMPosCone (subWeight (addWeight k α) k) := by
    have e : subWeight (addWeight k α) k = α := by
      funext i; simp [subWeight, addWeight]
    rw [e]; exact mcone_root α hα
  have := L1 V _ hM (by omega)
  have hz : α = zeroWeight g := by
    funext i; have := congrFun this i; simp only [addWeight, zeroWeight] at this ⊢; linarith
  have := levi_H hα
  rw [hz, H, F_zero] at this
  exact lt_irrefl _ this

theorem leviZeroDual (α : Weight g) (hα : IsLeviPosRoot α) :
    V.mult (addWeight (dualWeight k) α) = 0 := by
  rw [← mult_dual, dual_add, dualdual]
  exact leviZero V _ (levi_dual hα)

theorem part2 (hk : IsGDominant k) (D : LeviDecomposition V) :
        constituentCount D.constituents k = 1 ∧
        constituentCount D.constituents (dualWeight k) = 1 ∧
        (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0) ∧
        (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight (dualWeight k) α) = 0) ∧
        (∀ μ : Weight g, 0 < V.mult μ →
          -(weightSum k) ≤ weightSum μ ∧
          weightSum μ ≤ weightSum k ∧
          (weightSum k - weightSum μ) % 2 = 0) ∧
        (∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ) ∧
        (k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length) := by
  have hwpos : ∀ c ∈ D.constituents, 0 < V.mult c.hw := by
    intro c hc
    rw [D.sum_mult]
    have := le_sum_map D.constituents (fun d => d.mod.mult c.hw) c hc
    simp only [c.mod.mult_highest] at this
    omega
  have c1 : constituentCount D.constituents k = 1 := by
    rw [count_eq, ← D.sum_mult, V.mult_highest]
    intro c hc hp
    exact L1 V c.hw (c.mod.support_le k hp) (hwpos c hc)
  have c2 : constituentCount D.constituents (dualWeight k) = 1 := by
    rw [count_eq, ← D.sum_mult, mult_dual, V.mult_highest]
    intro c hc hp
    have hM := mcone_dual (c.mod.support_le _ hp)
    rw [dual_sub, dualdual] at hM
    have := L1 V _ hM (by rw [mult_dual]; exact hwpos c hc)
    rw [← this, dualdual]
  have hne : k ≠ zeroWeight g → dualWeight k ≠ k := by
    intro hk0 h
    apply hk0
    funext i
    have h1 : -(k (revFin i)) = k i := congrFun h i
    have := hk.2 i
    have := hk.2 (revFin i)
    show k i = 0
    omega
  refine ⟨c1, c2, leviZero V, leviZeroDual V, fun μ hμ => ?_, mult_neg V, fun hk0 => ⟨hne hk0, ?_⟩⟩
  · have ws : ∀ u : Weight g, weightSum u = F (fun _ => (1 : ℤ)) u := by
      intro u
      have aux : ∀ (n : Nat) (h : n ≤ g), weightSumAux u n h =
          ∑ i ∈ Finset.range n, (if h : i < g then u ⟨i, h⟩ else 0) := by
        intro n
        induction n with
        | zero => intro h; simp [weightSumAux]
        | succ n ih => intro h; rw [weightSumAux, ih (by omega), Finset.sum_range_succ, dif_pos (show n < g by omega)]
      rw [weightSum, aux, Finset.sum_range]
      simp [F]
    obtain ⟨n, hn, e1⟩ := gcone_S (V.support_le μ hμ)
    obtain ⟨m, hm, e2⟩ := gcone_S (V.support_le (negWeight μ) (by rw [mult_neg]; exact hμ))
    rw [F_sub] at e1 e2
    rw [F_neg] at e2
    rw [ws, ws]
    refine ⟨by omega, by omega, by omega⟩
  · have := count_two D.constituents k (dualWeight k) (fun h => hne hk0 h.symm)
    omega

end P2

section P3

open Classical

def IsPm {g : Nat} (μ : Weight g) : Prop := ∃ i, μ = basisWeight i ∨ μ = negWeight (basisWeight i)

theorem weyl_basis {g : Nat} (w : WeylCg g) (i : Fin g) : weylAct w (basisWeight i) =
    if w.signs (w.perm i) then basisWeight (w.perm i) else negWeight (basisWeight (w.perm i)) := by
  have key : ∀ m, (w.invPerm m = i) ↔ (m = w.perm i) :=
    fun m => ⟨fun h => by rw [← h, w.right_inv], fun h => by rw [h, w.left_inv]⟩
  funext m
  by_cases hm : m = w.perm i
  · subst hm
    cases h : w.signs (w.perm i) <;> simp [weylAct, basisWeight, negWeight, h, w.left_inv]
  · cases h : w.signs (w.perm i) <;> simp [weylAct, basisWeight, negWeight, hm, key]

theorem weyl_neg {g : Nat} (w : WeylCg g) (ν : Weight g) :
    weylAct w (negWeight ν) = negWeight (weylAct w ν) := by
  funext m; simp only [weylAct, negWeight]; split_ifs <;> rfl

theorem pm_weyl {g : Nat} (w : WeylCg g) (μ : Weight g) (h : IsPm μ) : IsPm (weylAct w μ) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · rw [weyl_basis]; split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨_, Or.inr rfl⟩
  · rw [weyl_neg, weyl_basis]; split_ifs
    · exact ⟨_, Or.inr rfl⟩
    · refine ⟨w.perm i, Or.inl ?_⟩; funext m; simp [negWeight]

def winv {g : Nat} (w : WeylCg g) : WeylCg g :=
  ⟨fun i => w.signs (w.perm i), w.invPerm, w.perm, w.right_inv, w.left_inv⟩

theorem weyl_winv {g : Nat} (w : WeylCg g) (μ : Weight g) : weylAct (winv w) (weylAct w μ) = μ := by
  funext i
  simp only [weylAct, winv]
  rw [w.left_inv]
  by_cases h : w.signs (w.perm i) = true <;> simp [h]

theorem pm_iff {g : Nat} (w : WeylCg g) (μ : Weight g) : IsPm (weylAct w μ) ↔ IsPm μ :=
  ⟨fun h => by simpa [weyl_winv] using pm_weyl (winv w) _ h, pm_weyl w μ⟩

theorem e_ne_neg {g : Nat} (i j : Fin g) : basisWeight i ≠ negWeight (basisWeight j) := by
  intro h
  have := congrFun h i
  simp only [basisWeight, negWeight] at this
  split_ifs at this <;> omega

noncomputable def V3 (g : Nat) (hg : 1 ≤ g) : GWeightModule g (basisWeight ⟨0, hg⟩) where
  mult μ := if IsPm μ then 1 else 0
  mult_highest := if_pos ⟨⟨0, hg⟩, Or.inl rfl⟩
  support_le μ h := by
    have hp : IsPm μ := by
      by_contra hn; rw [if_neg hn] at h; exact lt_irrefl _ h
    obtain ⟨i, rfl | rfl⟩ := hp
    · by_cases hi : i = ⟨0, hg⟩
      · subst hi; rw [sub_self_w]; exact .zero
      · exact gcone_root _ (Or.inl ⟨_, _, Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)), rfl⟩)
    · refine gcone_root _ (Or.inr ⟨⟨0, hg⟩, i, Nat.zero_le _, ?_⟩)
      funext m; simp [subWeight, negWeight, addWeight]
  weyl_inv w μ := by
    by_cases h : IsPm μ
    · rw [if_pos h, if_pos ((pm_iff w μ).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((pm_iff w μ).mp h'))]

theorem dualE1 (g : Nat) (hg : 1 ≤ g) :
    dualWeight (basisWeight (⟨0, hg⟩ : Fin g)) = negWeight (basisWeight ⟨g - 1, by omega⟩) := by
  funext m
  have : revFin m = (⟨0, hg⟩ : Fin g) ↔ m = ⟨g - 1, by omega⟩ := by
    simp only [Fin.ext_iff, revFin]; have := m.isLt; omega
  simp only [dualWeight, negWeight, basisWeight, this]

theorem e1Dom (g : Nat) (hg : 1 ≤ g) : IsGDominant (basisWeight (⟨0, hg⟩ : Fin g)) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have : j ≠ ⟨0, hg⟩ := fun h => by rw [h] at hij; simp at hij
    simp only [basisWeight, if_neg this]
    split_ifs <;> omega
  · simp only [basisWeight]; split_ifs <;> omega

noncomputable def C1 (g : Nat) (hg : 1 ≤ g) : MConstituent g where
  hw := basisWeight ⟨0, hg⟩
  dom := (e1Dom g hg).1
  mod := {
    mult := fun μ => if ∃ i, μ = basisWeight i then 1 else 0
    mult_highest := if_pos ⟨_, rfl⟩
    support_le := fun μ h => by
      have hp : ∃ i, μ = basisWeight i := by
        by_contra hn; rw [if_neg hn] at h; exact lt_irrefl _ h
      obtain ⟨i, rfl⟩ := hp
      by_cases hi : i = ⟨0, hg⟩
      · subst hi; rw [sub_self_w]; exact .zero
      · exact mcone_root _ ⟨_, _, Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)), rfl⟩ }

noncomputable def C2 (g : Nat) (hg : 1 ≤ g) : MConstituent g where
  hw := dualWeight (basisWeight ⟨0, hg⟩)
  dom := dualDom (e1Dom g hg).1
  mod := {
    mult := fun μ => if ∃ i, μ = negWeight (basisWeight i) then 1 else 0
    mult_highest := if_pos ⟨_, dualE1 g hg⟩
    support_le := fun μ h => by
      have hp : ∃ i, μ = negWeight (basisWeight i) := by
        by_contra hn; rw [if_neg hn] at h; exact lt_irrefl _ h
      obtain ⟨i, rfl⟩ := hp
      rw [dualE1 g hg]
      have e : subWeight (negWeight (basisWeight (⟨g - 1, by omega⟩ : Fin g))) (negWeight (basisWeight i))
          = subWeight (basisWeight i) (basisWeight ⟨g - 1, by omega⟩) := by
        funext m; simp only [subWeight, negWeight]; ring
      rw [e]
      by_cases hi : i = ⟨g - 1, by omega⟩
      · rw [hi, sub_self_w]; exact .zero
      · refine mcone_root _ ⟨_, _, ?_, rfl⟩
        have := i.isLt
        have : i.val ≠ g - 1 := fun h => hi (Fin.ext h)
        show i.val < g - 1
        omega }

theorem part3 (g : Nat) (hg : 1 ≤ g) :
    IsGDominant (basisWeight (⟨0, hg⟩ : Fin g)) ∧
      ∃ (V : GWeightModule g (basisWeight (⟨0, hg⟩ : Fin g))) (D : LeviDecomposition V),
        D.constituents.length = 2 ∧
        constituentCount D.constituents (basisWeight (⟨0, hg⟩ : Fin g)) = 1 ∧
        constituentCount D.constituents (dualWeight (basisWeight (⟨0, hg⟩ : Fin g))) = 1 := by
  have hne : dualWeight (basisWeight (⟨0, hg⟩ : Fin g)) ≠ basisWeight (⟨0, hg⟩ : Fin g) := by
    rw [dualE1]; exact fun h => e_ne_neg _ _ h.symm
  let D : LeviDecomposition (V3 g hg) := {
    constituents := [C1 g hg, C2 g hg]
    sum_mult := fun μ => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, V3, C1, C2]
      by_cases h1 : ∃ i, μ = basisWeight i
      · have h2 : ¬ ∃ i, μ = negWeight (basisWeight i) := by
          rintro ⟨j, hj⟩; obtain ⟨i, hi⟩ := h1; exact e_ne_neg i j (hi.symm.trans hj)
        obtain ⟨i, hi⟩ := h1
        rw [if_pos ⟨i, Or.inl hi⟩, if_pos ⟨i, hi⟩, if_neg h2]; norm_num
      · by_cases h2 : ∃ i, μ = negWeight (basisWeight i)
        · obtain ⟨i, hi⟩ := h2
          rw [if_pos ⟨i, Or.inr hi⟩, if_neg h1, if_pos ⟨i, hi⟩]; norm_num
        · have : ¬ IsPm μ := by
            rintro ⟨i, hi | hi⟩
            · exact h1 ⟨i, hi⟩
            · exact h2 ⟨i, hi⟩
          rw [if_neg this, if_neg h1, if_neg h2]; norm_num }
  refine ⟨e1Dom g hg, V3 g hg, D, rfl, ?_, ?_⟩
  · show (if weightEqb (basisWeight (⟨0, hg⟩ : Fin g)) (basisWeight ⟨0, hg⟩) then 1 else 0) +
      ((if weightEqb (dualWeight (basisWeight (⟨0, hg⟩ : Fin g))) (basisWeight ⟨0, hg⟩) then 1 else 0) + 0) = 1
    rw [if_pos ((eqb_iff _ _).mpr rfl), if_neg (fun h => hne ((eqb_iff _ _).mp h))]
  · show (if weightEqb (basisWeight (⟨0, hg⟩ : Fin g)) (dualWeight (basisWeight ⟨0, hg⟩)) then 1 else 0) +
      ((if weightEqb (dualWeight (basisWeight (⟨0, hg⟩ : Fin g))) (dualWeight (basisWeight ⟨0, hg⟩)) then 1 else 0) + 0) = 1
    rw [if_neg (fun h => hne ((eqb_iff _ _).mp h).symm), if_pos ((eqb_iff _ _).mpr rfl)]

end P3

end OMA.P344744

open OMA.S_mo_344744 in
theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  refine ⟨fun g k hk => ⟨hk.1, OMA.P344744.dualDom hk.1,
    ⟨OMA.P344744.wRel g, OMA.P344744.wRel_act k, fun α => ?_, fun α => ?_⟩,
    fun V D => OMA.P344744.part2 V hk D⟩, fun g hg => OMA.P344744.part3 g hg⟩
  · rw [OMA.P344744.wRel_act]
    exact ⟨fun h => by simpa [OMA.P344744.dualdual] using OMA.P344744.levi_dual h, OMA.P344744.levi_dual⟩
  · rw [OMA.P344744.wRel_act]
    have e : ∀ β : Weight g, dualWeight β = OMA.P344744.rv (negWeight β) := fun β => rfl
    rw [e]
    exact ⟨fun h => by simpa [OMA.P344744.rvrv] using OMA.P344744.siegel_rv h, OMA.P344744.siegel_rv⟩
