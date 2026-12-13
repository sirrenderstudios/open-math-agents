-- Upstream: statements/mo-56728.lean (declaration OMA.S_mo_56728.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_56728
import Mathlib

open OMA.S_mo_56728

namespace OMA.Aux56728

def T {A : Type} (R : A → A → Prop) : ℕ → A → Prop
  | 0, a => ¬ R a a ∧ ¬ ∃ b, R a b
  | n + 1, a => ∃ b, ¬ R b b ∧ R a b ∧ T R n b

theorem tail_sem {A : Type} (R : A → A → Prop) (n : ℕ) :
    ∀ (u v : Fin 3), u ≠ v → ∀ ρ : Fin 3 → A,
      evalBin R ρ (tailFormula n u v) ↔ T R n (ρ u) := by
  induction n with
  | zero =>
    intro u v huv ρ
    simp [tailFormula, evalBin, T, Function.update_of_ne huv]
  | succ n ih =>
    intro u v huv ρ
    simp only [tailFormula, evalBin, T]
    apply exists_congr
    intro a
    rw [ih v u huv.symm]
    simp [Function.update_of_ne huv]

def pb : FO3BinUn → ℕ
  | .rel _ _ => 0
  | .un k _ => k + 1
  | .not φ => pb φ
  | .and φ ψ => max (pb φ) (pb ψ)
  | .ex _ φ => pb φ

theorem tv : ∀ u v : Fin 3, u ≠ thirdVar u v ∧ v ≠ thirdVar u v := by decide

theorem ov : ∀ u : Fin 3, u ≠ otherVar u := by decide

theorem trans_sem {A B : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (R : B → B → Prop)
    (ι : A → B) (N : ℕ)
    (h1 : ∀ b, R b b ↔ ∃ a, ι a = b)
    (hE : ∀ a a', E a a' ↔ ∃ w, ¬ R w w ∧ R (ι a) w ∧ R w (ι a'))
    (hP : ∀ k a, k < N → (P k a ↔ T R (k + 2) (ι a))) :
    ∀ (φ : FO3BinUn), pb φ ≤ N → ∀ ρ : Fin 3 → A,
      evalBin R (ι ∘ ρ) (transInner φ) ↔ evalBinUn E P ρ φ := by
  intro φ
  induction φ with
  | rel u v =>
    intro _ ρ
    obtain ⟨hu, hv⟩ := tv u v
    simp only [transInner, edgeFormula, evalBin, evalBinUn]
    rw [hE]
    apply exists_congr
    intro w
    simp [Function.update_of_ne hu, Function.update_of_ne hv]
  | un k u =>
    intro hb ρ
    have hk : k < N := by simp only [pb] at hb; omega
    simp only [transInner, evalBinUn]
    exact (tail_sem R _ u (otherVar u) (ov u) _).trans (hP k (ρ u) hk).symm
  | not φ ih =>
    intro hb ρ
    have hb' : pb φ ≤ N := by simpa only [pb] using hb
    simp only [transInner, evalBin, evalBinUn]
    rw [ih hb']
  | and φ ψ ih1 ih2 =>
    intro hb ρ
    have hb' : pb φ ≤ N ∧ pb ψ ≤ N := by simpa [pb] using hb
    simp only [transInner, evalBin, evalBinUn]
    rw [ih1 hb'.1, ih2 hb'.2]
  | ex v φ ih =>
    intro hb ρ
    have hb' : pb φ ≤ N := by simpa only [pb] using hb
    simp only [transInner, evalBin, evalBinUn, Function.update_self]
    constructor
    · rintro ⟨b, hb1, hb2⟩
      obtain ⟨a, rfl⟩ := (h1 b).1 hb1
      rw [← Function.comp_update] at hb2
      exact ⟨a, (ih hb' _).1 hb2⟩
    · rintro ⟨a, ha⟩
      refine ⟨ι a, (h1 _).2 ⟨a, rfl⟩, ?_⟩
      rw [← Function.comp_update]
      exact (ih hb' _).2 ha

def RB {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) :
    A ⊕ (A × A) ⊕ Fin (N + 2) → A ⊕ (A × A) ⊕ Fin (N + 2) → Prop
  | .inl _, .inl _ => True
  | .inl a, .inr (.inl p) => a = p.1 ∧ E p.1 p.2
  | .inl a, .inr (.inr j) => ∃ k, k < N ∧ P k a ∧ j.val = k + 1
  | .inr (.inl p), .inl b => b = p.2
  | .inr (.inr j), .inr (.inr i) => i.val + 1 = j.val
  | _, _ => False

theorem RB_loop {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ)
    (b : A ⊕ (A × A) ⊕ Fin (N + 2)) : RB E P N b b ↔ ∃ a, Sum.inl a = b := by
  rcases b with a | p | j <;> simp [RB]

theorem RB_E {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (a a' : A) :
    E a a' ↔ ∃ w, ¬ RB E P N w w ∧ RB E P N (Sum.inl a) w ∧ RB E P N w (Sum.inl a') := by
  constructor
  · intro h
    exact ⟨.inr (.inl (a, a')), by simp [RB], by simp [RB, h], by simp [RB]⟩
  · rintro ⟨w, h1, h2, h3⟩
    rcases w with x | p | j
    · simp [RB] at h1
    · simp only [RB] at h2 h3
      obtain ⟨rfl, h2⟩ := h2
      subst h3
      exact h2
    · simp [RB] at h3

theorem T_c {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (n : ℕ) :
    ∀ j : Fin (N + 2), T (RB E P N) n (.inr (.inr j)) ↔ j.val = n := by
  induction n with
  | zero =>
    intro j
    rw [T]
    constructor
    · rintro ⟨-, h⟩
      by_contra hj
      apply h
      refine ⟨.inr (.inr ⟨j.val - 1, by omega⟩), ?_⟩
      simp only [RB]
      omega
    · intro hj
      refine ⟨by simp [RB], ?_⟩
      rintro ⟨b, hb⟩
      rcases b with x | p | i
      · simp [RB] at hb
      · simp [RB] at hb
      · simp only [RB] at hb
        omega
  | succ n ih =>
    intro j
    rw [T]
    constructor
    · rintro ⟨b, h1, h2, h3⟩
      rcases b with x | p | i
      · simp [RB] at h2
      · simp [RB] at h2
      · simp only [RB] at h2
        have := (ih i).1 h3
        omega
    · intro hj
      refine ⟨.inr (.inr ⟨n, by omega⟩), by simp [RB], ?_, (ih _).2 rfl⟩
      simp only [RB]
      omega

theorem T_w {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (n : ℕ) (p : A × A) :
    ¬ T (RB E P N) (n + 1) (.inr (.inl p)) := by
  rw [T]
  rintro ⟨b, h1, h2, -⟩
  rcases b with x | q | i
  · exact h1 (by simp [RB])
  · simp [RB] at h2
  · simp [RB] at h2

theorem RB_P {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (N : ℕ) (k : ℕ) (a : A)
    (hk : k < N) : P k a ↔ T (RB E P N) (k + 2) (Sum.inl a) := by
  rw [T]
  constructor
  · intro h
    refine ⟨.inr (.inr ⟨k + 1, by omega⟩), by simp [RB], ?_, (T_c E P N _ _).2 rfl⟩
    simp only [RB]
    exact ⟨k, hk, h, rfl⟩
  · rintro ⟨b, h1, h2, h3⟩
    rcases b with x | q | i
    · exact absurd (by simp [RB]) h1
    · exact absurd h3 (T_w E P N _ _)
    · simp only [RB] at h2
      obtain ⟨k', hk', hP, hi⟩ := h2
      have := (T_c E P N _ _).1 h3
      have : k' = k := by omega
      subst this
      exact hP

theorem fwd (φ : FO3BinUn) {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A)
    (h : evalBinUn E P ρ φ) :
    evalBin (RB E P (pb φ)) (Sum.inl ∘ ρ) (translateSat φ) := by
  simp only [translateSat, evalBin]
  refine ⟨by simp [RB], by simp [RB], by simp [RB], ?_⟩
  exact (trans_sem E P (RB E P (pb φ)) Sum.inl (pb φ) (RB_loop E P _) (RB_E E P _)
    (RB_P E P _) φ le_rfl ρ).2 h

theorem bwd (φ : FO3BinUn) {B : Type} (R : B → B → Prop) (ρ : Fin 3 → B)
    (h : evalBin R ρ (translateSat φ)) :
    ∃ ρ' : Fin 3 → {b : B // R b b},
      evalBinUn (fun a a' : {b : B // R b b} => ∃ w, ¬ R w w ∧ R a.1 w ∧ R w a'.1)
        (fun k (a : {b : B // R b b}) => T R (k + 2) a.1) ρ' φ := by
  simp only [translateSat, evalBin] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hl : ∀ i : Fin 3, R (ρ i) (ρ i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨fun i => ⟨ρ i, hl i⟩, ?_⟩
  refine (trans_sem _ _ R Subtype.val (pb φ) ?_ (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    φ le_rfl _).1 h3
  intro b
  constructor
  · intro hb
    exact ⟨⟨b, hb⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact a.2

theorem embed_sem {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (ψ : FO3Bin) :
    ∀ ρ : Fin 3 → A, evalBinUn E P ρ (embedBin ψ) ↔ evalBin E ρ ψ := by
  induction ψ with
  | rel u v => intro ρ; simp [embedBin, evalBin, evalBinUn]
  | not φ ih => intro ρ; simp [embedBin, evalBin, evalBinUn, ih]
  | and φ ψ ih1 ih2 => intro ρ; simp [embedBin, evalBin, evalBinUn, ih1, ih2]
  | ex v φ ih => intro ρ; simp [embedBin, evalBin, evalBinUn, ih]

theorem sat_iff (φ : FO3BinUn) : SatBinUn φ ↔ SatBin (translateSat φ) := by
  constructor
  · rintro ⟨A, hne, E, P, ρ, h⟩
    exact ⟨_, ⟨Sum.inl (ρ 0)⟩, _, _, fwd φ E P ρ h⟩
  · rintro ⟨B, hne, R, ρ, h⟩
    obtain ⟨ρ', h'⟩ := bwd φ R ρ h
    exact ⟨_, ⟨ρ' 0⟩, _, _, ρ', h'⟩

theorem finsat_iff (φ : FO3BinUn) : FinSatBinUn φ ↔ FinSatBin (translateSat φ) := by
  constructor
  · rintro ⟨A, hA, hne, E, P, ρ, h⟩
    have := hA
    exact ⟨_, inferInstance, ⟨Sum.inl (ρ 0)⟩, _, _, fwd φ E P ρ h⟩
  · rintro ⟨B, hB, hne, R, ρ, h⟩
    have := hB
    obtain ⟨ρ', h'⟩ := bwd φ R ρ h
    exact ⟨_, Fintype.ofFinite _, ⟨ρ' 0⟩, _, _, ρ', h'⟩

end OMA.Aux56728

open OMA.Aux56728

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  refine ⟨sat_iff, finsat_iff, ?_, ?_⟩
  · intro φ
    have e1 : ValidBinUn φ ↔ ¬ SatBinUn (.not φ) := by
      constructor
      · rintro hv ⟨A, hne, E, P, ρ, h⟩
        have := hne
        exact h (hv A E P ρ)
      · intro hn A _ E P ρ
        by_contra h
        exact hn ⟨A, inferInstance, E, P, ρ, h⟩
    have e2 : ValidBin (translateValid φ) ↔ ¬ SatBin (translateSat (.not φ)) := by
      constructor
      · rintro hv ⟨A, hne, R, ρ, h⟩
        have := hne
        exact hv A R ρ h
      · intro hn A _ R ρ
        intro h
        exact hn ⟨A, inferInstance, R, ρ, h⟩
    rw [e1, e2, sat_iff]
  · intro ψ
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨A, hne, R, ρ, h⟩
        exact ⟨A, hne, R, fun _ _ => True, ρ, (embed_sem _ _ ψ ρ).2 h⟩
      · rintro ⟨A, hne, E, P, ρ, h⟩
        exact ⟨A, hne, E, ρ, (embed_sem _ _ ψ ρ).1 h⟩
    · constructor
      · rintro ⟨A, hA, hne, R, ρ, h⟩
        exact ⟨A, hA, hne, R, fun _ _ => True, ρ, (embed_sem _ _ ψ ρ).2 h⟩
      · rintro ⟨A, hA, hne, E, P, ρ, h⟩
        exact ⟨A, hA, hne, E, ρ, (embed_sem _ _ ψ ρ).1 h⟩
    · constructor
      · intro hv A _ E P ρ
        exact (embed_sem _ _ ψ ρ).2 (hv A E ρ)
      · intro hv A _ R ρ
        exact (embed_sem _ _ ψ ρ).1 (hv A R (fun _ _ => True) ρ)
