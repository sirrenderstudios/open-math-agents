-- Upstream: statements/mo-421544.lean (declaration OMA.S_mo_421544.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_421544
import Mathlib

namespace OMA.P421544
open OMA.S_mo_421544

theorem prs (m n : Nat) : cantorPair m (n + 1) = cantorPair (m + 1) n + 1 := by
  unfold cantorPair
  rw [show m + (n + 1) = m + 1 + n by omega]
  omega

theorem pzs (s : Nat) : cantorPair (s + 1) 0 = cantorPair 0 s + 1 := by
  have h : (s + 1 + 0) * (s + 1 + 0 + 1) = s * (s + 1) + (s + 1) * 2 := by ring
  unfold cantorPair
  rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  simp only [zero_add]
  omega

theorem u1 (z s : Nat) (h : cantorUnpair z = (0, s)) : cantorUnpair (z + 1) = (s + 1, 0) := by
  simp only [cantorUnpair, h]

theorem u2 (z m s : Nat) (h : cantorUnpair z = (m + 1, s)) :
    cantorUnpair (z + 1) = (m, s + 1) := by
  simp only [cantorUnpair, h]

theorem up0 : ∀ s n m : Nat, m + n = s → cantorUnpair (cantorPair m n) = (m, n) := by
  intro s
  induction s with
  | zero =>
    intro n m h
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    rfl
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      intro m h
      obtain rfl : m = k + 1 := by omega
      rw [pzs, u1 _ _ (ihk k 0 (by omega))]
    | succ n ih =>
      intro m h
      rw [prs, u2 _ _ _ (ih (m + 1) (by omega))]

theorem up (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := up0 _ n m rfl

theorem pu (z : Nat) : cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rcases h : cantorUnpair z with ⟨a, b⟩
    rw [h] at ih
    cases a with
    | zero =>
      rw [u1 _ _ h]
      simp only at ih ⊢
      rw [pzs, ih]
    | succ m =>
      rw [u2 _ _ _ h]
      simp only at ih ⊢
      rw [prs, ih]

theorem sub {M : Type} (E : M → M → Prop) (φ : SetFormula) :
    ∀ (σ : Nat → Nat) (ρ : Nat → M), Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ with
  | mem i j => intro σ ρ; exact Iff.rfl
  | eq i j => intro σ ρ; exact Iff.rfl
  | neg φ ih => intro σ ρ; simp only [substVar, Sat, ih]
  | imp φ ψ ih1 ih2 => intro σ ρ; simp only [substVar, Sat, ih1, ih2]
  | ex φ ih =>
    intro σ ρ
    simp only [substVar, Sat]
    apply exists_congr
    intro a
    rw [ih]
    have : (fun i => envCons a ρ (liftRenaming σ i)) = envCons a (fun i => ρ (σ i)) := by
      funext i
      cases i <;> rfl
    rw [this]

theorem p3 (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (F : SetFormula) (params : Nat → M)
    (hE : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
      realOfElem E natEmb a m ↔ Sat M E F (envCons (natEmb n) (envCons (natEmb m) params))) :
    IsDefinableReal M E natEmb
        (fun n => Sat M E (diagFormula F) (envCons (natEmb n) params)) ∧
      (∀ a : M, ¬ ∀ n : Nat,
        Sat M E (diagFormula F) (envCons (natEmb n) params) ↔ realOfElem E natEmb a n) ∧
      ¬ IsGapOrdinal M E natEmb := by
  have hd : ∀ n, Sat M E (diagFormula F) (envCons (natEmb n) params) ↔
      ¬ Sat M E F (envCons (natEmb n) (envCons (natEmb n) params)) := by
    intro n
    unfold diagFormula
    simp only [Sat]
    rw [sub]
    exact not_congr (iff_of_eq (congrArg (Sat M E F) (by funext i; rcases i with _ | _ | k <;> rfl)))
  have hb : ∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula F) (envCons (natEmb n) params) ↔ realOfElem E natEmb a n := by
    intro a h
    obtain ⟨n, hn⟩ := hE a
    have := h n
    rw [hd, hn n] at this
    tauto
  refine ⟨⟨diagFormula F, params, fun n => Iff.rfl⟩, hb, ?_⟩
  intro hg
  obtain ⟨a, ha⟩ := hg _ ⟨diagFormula F, params, fun n => Iff.rfl⟩
  exact hb a ha

def s1 : Nat → Nat
  | 0 => 1
  | j + 1 => j + 4

def s0 : Nat → Nat
  | 0 => 0
  | j + 1 => j + 4

def sp : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | j + 3 => j + 4

def st : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | j + 3 => j + 4

def andF (p q : SetFormula) : SetFormula := .neg (.imp p (.neg q))

theorem sat_and {M : Type} (E : M → M → Prop) (p q : SetFormula) (ρ : Nat → M) :
    Sat M E (andF p q) ρ ↔ Sat M E p ρ ∧ Sat M E q ρ := by
  simp only [andF, Sat]
  tauto

section
variable {M : Type} (E : M → M → Prop) (φ : SetFormula) (a b c d : M) (ρ : Nat → M)

theorem S1 : Sat M E (substVar φ s1) (envCons a (envCons b (envCons c (envCons d ρ)))) ↔
    Sat M E φ (envCons b ρ) := by
  rw [sub]; apply iff_of_eq; congr 1; funext i; cases i <;> rfl

theorem S0 : Sat M E (substVar φ s0) (envCons a (envCons b (envCons c (envCons d ρ)))) ↔
    Sat M E φ (envCons a ρ) := by
  rw [sub]; apply iff_of_eq; congr 1; funext i; cases i <;> rfl

theorem Sp : Sat M E (substVar φ sp) (envCons a (envCons b (envCons c (envCons d ρ)))) ↔
    Sat M E φ (envCons b (envCons a (envCons c ρ))) := by
  rw [sub]; apply iff_of_eq; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

theorem St : Sat M E (substVar φ st) (envCons a (envCons b (envCons c (envCons d ρ)))) ↔
    Sat M E φ (envCons b (envCons a (envCons d ρ))) := by
  rw [sub]; apply iff_of_eq; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl
end

def enumF (L : ConstructibleLevel) (T : SetFormula) : SetFormula :=
  .ex (.ex (andF (substVar L.natPred s1) (andF (substVar L.natPred s0)
    (andF (substVar L.pairForm sp) (substVar T st)))))

theorem p4 (L : ConstructibleLevel) (hg : IsGapOrdinal L.M L.E L.natEmb) (x : L.M)
    (hw : IsRealWellOrder (realOfElem L.E L.natEmb x))
    (emb : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)) : False := by
  obtain ⟨T, hT⟩ := L.treeCoding x hw emb
  have key : ∀ a : L.M, ∃ n : Nat, ∀ m : Nat, realOfElem L.E L.natEmb a m ↔
      Sat L.M L.E (enumF L T) (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) := by
    intro a
    obtain ⟨e, he⟩ := hT a
    refine ⟨cantorPair (emb.toFun (L.stageOf a)) e, fun m => ?_⟩
    rw [he m]
    simp only [enumF, Sat, sat_and, S1, S0, Sp, St]
    constructor
    · intro h
      exact ⟨L.natEmb (emb.toFun (L.stageOf a)), L.natEmb e, (L.natPred_spec _).2 ⟨_, rfl⟩,
        (L.natPred_spec _).2 ⟨_, rfl⟩, (L.pairForm_spec _ _ _).2 rfl, h⟩
    · rintro ⟨k', e', h1, h2, h3, h4⟩
      obtain ⟨K, rfl⟩ := (L.natPred_spec k').1 h1
      obtain ⟨E', rfl⟩ := (L.natPred_spec e').1 h2
      have h5 := congrArg cantorUnpair ((L.pairForm_spec K E' _).1 h3)
      rw [up, up, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      exact h4
  exact (p3 L.M L.E L.natEmb (enumF L T) L.baseParams key).2.2 hg

def X5 (z : Nat) : Prop := (cantorUnpair z).1 < (cantorUnpair z).2

def E5 : Option Nat → Option Nat → Prop
  | some n, none => X5 n
  | _, _ => False

theorem rel5 (m n : Nat) : relOfReal (realOfElem E5 some none) m n ↔ m < n := by
  show X5 (cantorPair m n) ↔ m < n
  simp only [X5, up]

theorem p5 : ∃ (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (xω : M),
      IsRealWellOrder (realOfElem E natEmb xω) ∧
      Nonempty (StageOrderEmbedding Nat (fun a b => a < b) (realOfElem E natEmb xω)) ∧
      ¬ IsGapOrdinal M E natEmb := by
  have hr : relOfReal (realOfElem E5 some none) = fun m n => m < n := by
    funext m n
    exact propext (rel5 m n)
  refine ⟨Option Nat, E5, some, none, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨id, ?_, ?_⟩⟩, ?_⟩
  · intro m; rw [hr]; exact lt_irrefl m
  · intro a b c; rw [hr]; exact lt_trans
  · intro a b _ _; rw [hr]; dsimp only; omega
  · rw [hr]; exact wellFounded_lt
  · intro s; exact ⟨s + 1, Or.inl ((rel5 _ _).2 (by simp))⟩
  · intro a b h; exact (rel5 _ _).2 h
  · intro hg
    obtain ⟨a, ha⟩ := hg (fun _ => True) ⟨.eq 0 0, fun _ => none, fun n => ⟨fun _ => rfl, fun _ => trivial⟩⟩
    have h := (ha 0).1 trivial
    cases a with
    | none =>
      change X5 0 at h
      exact absurd h (by simp [X5, cantorUnpair])
    | some k => exact h

end OMA.P421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main := by
  refine ⟨⟨OMA.P421544.up, OMA.P421544.pu⟩, fun M E φ σ ρ => OMA.P421544.sub E φ σ ρ,
    fun M E natEmb F params hE => OMA.P421544.p3 M E natEmb F params hE,
    fun L hg x hw emb => OMA.P421544.p4 L hg x hw emb, OMA.P421544.p5⟩
