-- Upstream: statements/mo-102915.lean (declaration OMA.S_mo_102915.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_102915
import Mathlib.Logic.Basic
import Mathlib

namespace OMA.S_mo_102915

def toACG {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : AddCommGroup A :=
  letI : Zero A := ⟨G.zero⟩
  letI : Add A := ⟨G.add⟩
  letI : Neg A := ⟨G.neg⟩
  { add := G.add
    zero := G.zero
    neg := G.neg
    sub := fun a b => G.add a (G.neg b)
    add_assoc := h.1
    zero_add := h.2.1
    add_zero := h.2.2.1
    add_comm := h.2.2.2.1
    neg_add_cancel := fun a => by
      change G.add (G.neg a) a = G.zero
      rw [h.2.2.2.1]
      exact h.2.2.2.2 a
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

theorem p1a : ∀ {J1 J2 : Type} (G1 : AbGroupData J1) (G2 : AbGroupData J2)
        (phiPull : J2 → J1) (phiPush : J1 → J2) (d : Nat),
        IsGroupHom G1 G2 phiPush →
        (∀ x : J2, phiPush (phiPull x) = nsmul G2 d x) →
        ∀ x : J2, phiPull x = G1.zero → nsmul G2 d x = G2.zero := by
  intro J1 J2 G1 G2 phiPull phiPush d hh hc x hx
  rw [← hc x, hx, hh.1]

theorem p1b : ∀ {P1 P2 M : Type} (G1 : AbGroupData P1) (G2 : AbGroupData P2) (GM : AbGroupData M)
        (phiPush : P1 → P2),
        IsAbGroup G2 → IsAbGroup GM →
        IsGroupHom G1 G2 phiPush →
        ((∀ y : P2, CosetRel G2 phiPush y y) ∧
          (∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y1) ∧
          (∀ y1 y2 y3 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y3 →
            CosetRel G2 phiPush y1 y3)) ∧
        (∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          ∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → chi y1 = chi y2) ∧
        (∀ y1 y2 : P2, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (G2.add y1 y2) = GM.add (chi y1) (chi y2)) ∧
        (∀ x : P1, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (phiPush x) = GM.zero) ∧
        ((∀ y1 y2 : P2, (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) →
            CosetRel G2 phiPush y1 y2) →
          ∀ y1 y2 : P2,
            (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) ↔
            CosetRel G2 phiPush y1 y2) := by
  intro P1 P2 M G1 G2 GM phiPush h2 hM hh
  let i2 : AddCommGroup P2 := toACG G2 h2
  let iM : AddCommGroup M := toACG GM hM
  have a2 : ∀ x y : P2, G2.add x y = x + y := fun _ _ => rfl
  have n2 : ∀ x : P2, G2.neg x = -x := fun _ => rfl
  have z2 : G2.zero = (0 : P2) := rfl
  have aM : ∀ x y : M, GM.add x y = x + y := fun _ _ => rfl
  have nM : ∀ x : M, GM.neg x = -x := fun _ => rfl
  have zM : GM.zero = (0 : M) := rfl
  obtain ⟨h0, hadd, hneg⟩ := hh
  have resp : ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
      ∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → chi y1 = chi y2 := by
    rintro chi ⟨⟨c0, cadd, cneg⟩, cker⟩ y1 y2 ⟨x, hx⟩
    have e := congrArg chi hx
    rw [cker x, cadd, cneg] at e
    rw [aM, nM, zM] at e
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e)
  refine ⟨⟨fun y => ⟨G1.zero, ?_⟩, ?_, ?_⟩, resp, ?_, ?_, ?_⟩
  · rw [h0, a2, n2, z2]; exact add_neg_cancel y
  · rintro y1 y2 ⟨x, hx⟩
    refine ⟨G1.neg x, ?_⟩
    rw [hneg, ← hx, a2, n2, a2, n2, n2]
    abel
  · rintro y1 y2 y3 ⟨x, hx⟩ ⟨x', hx'⟩
    refine ⟨G1.add x x', ?_⟩
    rw [hadd, ← hx, ← hx']
    simp only [a2, n2]
    abel
  · rintro y1 y2 chi ⟨⟨_, cadd, _⟩, _⟩
    exact cadd y1 y2
  · rintro x chi ⟨_, cker⟩
    exact cker x
  · intro H y1 y2
    exact ⟨H y1 y2, fun hc chi hchi => resp chi hchi y1 y2 hc⟩

theorem p2 : (∀ c : Fin 3 × Fin 3, (∀ p : Fin 3 × Fin 3, char3Eval c (isog3Push p) = 0) ↔ c.2 = 0) ∧
      (∀ g1 g2 c1 : Fin 3, evIsog3 (g1 + g2) c1 = evIsog3 g1 c1 + evIsog3 g2 c1) ∧
      (∀ g : Fin 3, ∀ c1 c2 : Fin 3, evIsog3 g (c1 + c2) = evIsog3 g c1 + evIsog3 g c2) ∧
      (∀ g1 g2 : Fin 3, (∀ c1 : Fin 3, evIsog3 g1 c1 = evIsog3 g2 c1) → g1 = g2) ∧
      (∀ f : Fin 3 → Fin 3, (∀ c1 c2 : Fin 3, f (c1 + c2) = f c1 + f c2) →
        ∃ g : Fin 3, ∀ c1 : Fin 3, evIsog3 g c1 = f c1) ∧
      (∀ c : Fin 3 × Fin 3, (∀ p : Fin 3 × Fin 3, char3Eval c p = 0) ↔ c = (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold char3Eval isog3Push; decide
  · unfold evIsog3; decide
  · unfold evIsog3; decide
  · unfold evIsog3; decide
  · intro f hf
    refine ⟨f 1, fun c1 => ?_⟩
    have f0 : f 0 = 0 := by
      have := hf 0 0
      simp only [add_zero] at this
      have h2 : f 0 + f 0 - f 0 = f 0 - f 0 := by rw [← this]
      simpa using h2
    have f2 : f 2 = f 1 + f 1 := by
      have := hf 1 1
      exact this
    unfold evIsog3
    fin_cases c1
    · simp [f0]
    · simp
    · show (2 : Fin 3) * f 1 = f 2
      rw [f2]
      have k : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
      exact k (f 1)
  · unfold char3Eval; decide

theorem p3 : ∀ x : Fin 3 × Fin 3, f9Cube x = (1, 0) → x = (1, 0) := by
  unfold f9Cube f9Mul; decide

end OMA.S_mo_102915

open OMA.S_mo_102915 in
theorem OMA.solution : type_of% @OMA.S_mo_102915.main := ⟨⟨p1a, p1b⟩, p2, p3⟩
