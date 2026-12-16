-- Upstream: statements/mo-385188.lean (declaration OMA.S_mo_385188.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_385188
import Mathlib

open OMA.S_mo_385188

namespace OMA.P_mo_385188

def Paths {P : Type 1} : ForcingName P → Type
  | .mk ι sub _ => ι ⊕ (Σ x : ι, Paths (sub x))

def condAt {P : Type 1} : (a : ForcingName P) → Paths a → P
  | .mk _ _ cond, .inl x => cond x
  | .mk _ sub _, .inr ⟨x, q⟩ => condAt (sub x) q

theorem map_eq_self {P : Type 1} (π : P → P) (a : ForcingName P)
    (h : ∀ q : Paths a, π (condAt a q) = condAt a q) : ForcingName.map π a = a := by
  induction a with
  | mk ι sub cond ih =>
    simp only [ForcingName.map]
    congr 1
    · funext x
      exact ih x (fun q => h (.inr ⟨x, q⟩))
    · funext x
      exact h (.inl x)

theorem ext' {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (c d : EastonCond Q)
    (h : c.val = d.val) : c = d := by
  cases c; cases d; cases h; rfl

def upd {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset} (c : EastonCond Q) (κ : I)
    (x : (Q κ).Carrier) : EastonCond Q where
  val := Function.update c.val κ x
  bounded := by
    obtain ⟨b, hb⟩ := c.bounded
    refine ⟨max b κ, fun i hi => ?_⟩
    by_cases h : i = κ
    · rw [h]; exact le_max_right _ _
    · rw [Function.update_of_ne h] at hi
      exact le_trans (hb i hi) (le_max_left _ _)
  easton := by
    intro μ hμ
    obtain ⟨α, hα, h⟩ := c.easton μ hμ
    by_cases hk : κ < μ
    · refine ⟨max α κ, max_lt hα hk, fun i hi hv => ?_⟩
      by_cases h' : i = κ
      · rw [h']; exact le_max_right _ _
      · rw [Function.update_of_ne h'] at hv
        exact le_trans (h i hi hv) (le_max_left _ _)
    · refine ⟨α, hα, fun i hi hv => ?_⟩
      have h' : i ≠ κ := by
        rintro rfl; exact hk hi
      rw [Function.update_of_ne h'] at hv
      exact h i hi hv

theorem incompat (S : SplittingPoset) (a b : S.Carrier) :
    ∃ y z, S.le y a ∧ S.le z b ∧ ¬ ∃ w, S.le w y ∧ S.le w z := by
  obtain ⟨y1, y2, h1, h2, hn⟩ := S.splitting a
  by_cases hc : ∃ w, S.le w y1 ∧ S.le w b
  · obtain ⟨w1, hw1, hw1b⟩ := hc
    refine ⟨y2, w1, h2, hw1b, ?_⟩
    rintro ⟨w, hw2, hww⟩
    exact hn ⟨w, S.le_trans _ _ _ hww hw1, hw2⟩
  · refine ⟨y1, b, h1, S.le_refl b, ?_⟩
    exact hc

end OMA.P_mo_385188

open OMA.P_mo_385188 in
theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  intro I _ hbound Q p a
  -- support bound of a condition
  have hb : ∀ c : EastonCond Q, ∃ b : I, ∀ i, c.val i ≠ (Q i).top → i ≤ b := fun c => c.bounded
  choose bnd hbnd using hb
  obtain ⟨κ, hκ⟩ := hbound (Option (Paths a) × Bool)
    (fun t => match t with
      | (none, true) => bnd p.1
      | (none, false) => bnd p.2
      | (some q, true) => bnd (condAt a q).1
      | (some q, false) => bnd (condAt a q).2)
  have top_of : ∀ c : EastonCond Q, bnd c < κ → c.val κ = (Q κ).top := by
    intro c hc
    by_contra h
    exact absurd (lt_of_le_of_lt (hbnd c κ h) hc) (lt_irrefl _)
  let π : EastonCond Q × EastonCond Q → EastonCond Q × EastonCond Q :=
    fun q => (upd q.1 κ (q.2.val κ), upd q.2 κ (q.1.val κ))
  have fix : ∀ q : EastonCond Q × EastonCond Q, q.1.val κ = q.2.val κ → π q = q := by
    intro q h
    obtain ⟨q1, q2⟩ := q
    simp only [π, Prod.mk.injEq]
    constructor
    · apply ext'; simp only [upd]; rw [← h, Function.update_eq_self]
    · apply ext'; simp only [upd]; rw [h, Function.update_eq_self]
  have fixTop : ∀ q : EastonCond Q × EastonCond Q, bnd q.1 < κ → bnd q.2 < κ → π q = q := by
    intro q h1 h2
    apply fix
    rw [top_of _ h1, top_of _ h2]
  refine ⟨π, κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨q1, q2⟩ := q
    simp only [π, Prod.mk.injEq]
    constructor
    · apply ext'; simp only [upd, Function.update_self, Function.update_idem,
        Function.update_eq_self]
    · apply ext'; simp only [upd, Function.update_self, Function.update_idem,
        Function.update_eq_self]
  · intro q r
    obtain ⟨q1, q2⟩ := q
    obtain ⟨r1, r2⟩ := r
    simp only [ProdCond.le, EastonCond.le, π, upd]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases h : i = κ
        · subst h; simp only [Function.update_self]; exact h2 _
        · simp only [Function.update_of_ne h]; exact h1 i
      · by_cases h : i = κ
        · subst h; simp only [Function.update_self]; exact h1 _
        · simp only [Function.update_of_ne h]; exact h2 i
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases h : i = κ
        · subst h; have := h2 i; simp only [Function.update_self] at this; exact this
        · have := h1 i; simp only [Function.update_of_ne h] at this; exact this
      · by_cases h : i = κ
        · subst h; have := h1 i; simp only [Function.update_self] at this; exact this
        · have := h2 i; simp only [Function.update_of_ne h] at this; exact this
  · exact fixTop p (hκ (none, true)) (hκ (none, false))
  · apply map_eq_self
    intro q
    exact fixTop _ (hκ (some q, true)) (hκ (some q, false))
  · intro q
    simp only [π, upd, Function.update_self]
    exact ⟨trivial, trivial⟩
  · intro q
    obtain ⟨y, z, hy, hz, hn⟩ := incompat (Q κ) (q.1.val κ) (q.2.val κ)
    refine ⟨(upd q.1 κ y, upd q.2 κ z), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · by_cases h : i = κ
      · subst h; simp only [upd, Function.update_self]; exact hy
      · simp only [upd, Function.update_of_ne h]; exact (Q i).le_refl _
    · by_cases h : i = κ
      · subst h; simp only [upd, Function.update_self]; exact hz
      · simp only [upd, Function.update_of_ne h]; exact (Q i).le_refl _
    · rintro ⟨w, hw1, hw2⟩
      apply hn
      refine ⟨w.val κ, ?_, ?_⟩
      · have := hw1 κ; simp only [upd, Function.update_self] at this; exact this
      · have := hw2 κ; simp only [π, upd, Function.update_self] at this; exact this
