-- Upstream: statements/mo-131186.lean (declaration OMA.S_mo_131186.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_131186
import Mathlib.Logic.Basic
import Mathlib

namespace OMA.S_mo_131186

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

theorem p1 : ∀ {H G : Type} (GH : AbGroupData H) (GG : AbGroupData G)
      (d : H → G) (frH : H → H) (frG : G → G),
      IsAbGroup GH → IsAbGroup GG →
      IsGroupHom GH GG d → IsGroupHom GH GH frH → IsGroupHom GG GG frG →
      (∀ u : H, d (frH u) = frG (d u)) →
      (IsGroupHom GH GH (langMap GH frH) ∧
        IsGroupHom GG GG (langMap GG frG) ∧
        (∀ u : H, d (langMap GH frH u) = langMap GG frG (d u))) ∧
      ((∀ obj : G × H, HofibMor GH GG d frH obj obj GH.zero) ∧
        (∀ a b c : G × H, ∀ u v : H,
          HofibMor GH GG d frH a b u → HofibMor GH GG d frH b c v →
          HofibMor GH GG d frH a c (GH.add v u)) ∧
        (∀ a b : G × H, ∀ u : H,
          HofibMor GH GG d frH a b u → HofibMor GH GG d frH b a (GH.neg u))) ∧
      (∀ u : H, HofibMor GH GG d frH (GG.zero, GH.zero) (GG.zero, GH.zero) u ↔
        d u = GG.zero ∧ frH u = u) ∧
      ((∀ u : H, d u = GG.zero) → (∀ β : H, ∃ u : H, langMap GH frH u = β) →
        (∀ obj : G × H, HofibObj GG d frG obj ↔ frG obj.1 = obj.1) ∧
        (∀ a b : G × H, (∃ u : H, HofibMor GH GG d frH a b u) ↔ a.1 = b.1) ∧
        (∀ obj : G × H, ∀ u : H, HofibMor GH GG d frH obj obj u ↔ frH u = u)) := by
  intro H G GH GG d frH frG hH hG hd hfH hfG hcomm
  let iH : AddCommGroup H := toACG GH hH
  let iG : AddCommGroup G := toACG GG hG
  have aH : ∀ x y : H, GH.add x y = x + y := fun _ _ => rfl
  have nH : ∀ x : H, GH.neg x = -x := fun _ => rfl
  have zH : GH.zero = (0 : H) := rfl
  have aG : ∀ x y : G, GG.add x y = x + y := fun _ _ => rfl
  have nG : ∀ x : G, GG.neg x = -x := fun _ => rfl
  have zG : GG.zero = (0 : G) := rfl
  obtain ⟨d0, dadd, dneg⟩ := hd
  obtain ⟨h0, hadd, hneg⟩ := hfH
  obtain ⟨g0, gadd, gneg⟩ := hfG
  simp only [aH, nH, zH, aG, nG, zG] at d0 dadd dneg h0 hadd hneg g0 gadd gneg
  simp only [IsGroupHom, HofibMor, HofibObj, langMap, aH, nH, zH, aG, nG, zG]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h0]; abel
  · intro x y; rw [hadd]; abel
  · intro x; rw [hneg]; abel
  · rw [g0]; abel
  · intro x y; rw [gadd]; abel
  · intro x; rw [gneg]; abel
  · intro u; rw [dadd, dneg, hcomm]
  · intro obj
    rw [d0, h0]
    exact ⟨by abel, by abel⟩
  · rintro a b c u v ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [dadd, ← h3, ← h1]; abel
    · rw [hadd, ← h4, ← h2]; abel
  · rintro a b u ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [dneg, ← h1]; abel
    · rw [hneg, ← h2]; abel
  · intro u
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, ?_⟩
      have : frH u + -u = 0 := by simpa using h2
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this)
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨by abel, by abel⟩
  · intro hdz hsurj
    refine ⟨fun obj => ?_, fun a b => ?_, fun obj u => ?_⟩
    · rw [hdz, zero_add, ← sub_eq_add_neg, sub_eq_zero]
    · constructor
      · rintro ⟨u, h1, _⟩
        rw [← h1, hdz, zero_add]
      · intro h
        obtain ⟨u, hu⟩ := hsurj (b.2 + -a.2)
        refine ⟨u, ?_, ?_⟩
        · rw [hdz, zero_add, h]
        · rw [hu]; abel
    · rw [hdz, zero_add]
      constructor
      · rintro ⟨_, h2⟩
        have : frH u + -u = 0 := by
          have h3 : frH u + -u + obj.2 = 0 + obj.2 := by rw [h2, zero_add]
          exact add_right_cancel h3
        exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact this)
      · intro h
        rw [h]
        exact ⟨rfl, by abel⟩

theorem p2 : (∀ x : Fin 3 × Fin 3, f9Fr x = f9Mul x (f9Mul x x)) ∧
      (∀ x : Fin 3 × Fin 3, x ≠ (0, 0) → f9Mul (f9Lang x) x = f9Fr x) ∧
      (∀ x : Fin 3 × Fin 3, x ≠ (0, 0) →
        (f9Lang x = (1, 0) ↔ x = (1, 0) ∨ x = (2, 0))) ∧
      (f9Lang (2, 0) = (1, 0) ∧ ((2 : Fin 3), (0 : Fin 3)) ≠ (1, 0)) ∧
      (∀ y : Fin 3 × Fin 3, y ≠ (0, 0) →
        ((∃ x : Fin 3 × Fin 3, x ≠ (0, 0) ∧ f9Lang x = y) ↔ f9Mul y (f9Fr y) = (1, 0))) ∧
      (∀ x : Fin 2, x ≠ 0 → x = 1) := by
  unfold f9Lang f9Mul f9Fr f9Inv
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem p3 : (∀ a b : Fin 3, dualCube (a, b) = (a, 0)) ∧
      (∀ b : Fin 3, dualMul (1, b) (dualInv1 b) = (1, 0)) ∧
      (∀ b : Fin 3, dualMul (dualCube (1, b)) (dualInv1 b) = (1, -b)) ∧
      (∀ v : Fin 3, ∃ b : Fin 3, -b = v ∧ ∀ b' : Fin 3, -b' = v → b' = b) := by
  unfold dualCube dualMul dualInv1
  refine ⟨by decide, by decide, by decide, by decide⟩

end OMA.S_mo_131186

open OMA.S_mo_131186 in
theorem OMA.solution : type_of% @OMA.S_mo_131186.main := ⟨p1, p2, p3⟩
