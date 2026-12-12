-- Upstream: statements/mo-420705.lean (declaration OMA.S_mo_420705.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_420705
import Mathlib

namespace OMA.P420705
open OMA.S_mo_420705

section
variable (V : IntInnerSpace)

theorem iar (u v w : V.Vec) : V.inner u (V.add v w) = V.inner u v + V.inner u w := by
  rw [V.inner_symm, V.inner_add_left, V.inner_symm v, V.inner_symm w]

theorem izl (w : V.Vec) : V.inner V.zero w = 0 := by
  have h := V.inner_add_left V.zero V.zero w
  rw [V.zero_add] at h
  omega

theorem izr (w : V.Vec) : V.inner w V.zero = 0 := by
  rw [V.inner_symm]; exact izl V w
end

section
variable (C : IntInnerComplex)

theorem adj' (k : Nat) (x : (C.Omega k).Vec) (y : (C.Omega (k + 1)).Vec) :
    (C.Omega k).inner (C.dAdj k y) x = (C.Omega (k + 1)).inner y (C.d k x) := by
  rw [(C.Omega k).inner_symm, ← C.adj, (C.Omega (k + 1)).inner_symm]

theorem dz (k : Nat) : C.d k (C.Omega k).zero = (C.Omega (k + 1)).zero := by
  rw [← (C.Omega (k + 1)).inner_eq_zero_iff, C.adj, izl]

theorem daz (k : Nat) : C.dAdj k (C.Omega (k + 1)).zero = (C.Omega k).zero := by
  rw [← (C.Omega k).inner_eq_zero_iff, adj', izl]

theorem dd' (n : Nat) (w : (C.Omega (n + 2)).Vec) :
    C.dAdj n (C.dAdj (n + 1) w) = (C.Omega n).zero := by
  rw [← (C.Omega n).inner_eq_zero_iff, ← C.adj, ← C.adj, C.d_comp_d, izl]

theorem pc (n : Nat) (x : (C.Omega (n + 1)).Vec) :
    (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
        0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
        (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
          C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero) := by
  have h1 : (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
      (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
        (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := by
    simp only [hodgeLap]
    rw [iar, ← C.adj, (C.Omega (n + 1)).inner_symm x (C.d n (C.dAdj n x)), C.adj n (C.dAdj n x) x]
  have a1 := (C.Omega (n + 2)).inner_nonneg (C.d (n + 1) x)
  have a2 := (C.Omega n).inner_nonneg (C.dAdj n x)
  refine ⟨h1, by omega, ?_, ?_⟩
  · intro h
    rw [h, izr] at h1
    exact ⟨((C.Omega (n + 2)).inner_eq_zero_iff _).1 (by omega),
      ((C.Omega n).inner_eq_zero_iff _).1 (by omega)⟩
  · rintro ⟨h2, h3⟩
    simp only [hodgeLap]
    rw [h2, h3, daz, dz, (C.Omega (n + 1)).zero_add]
end

theorem p1 (C : IntInnerComplex) (n : Nat) :
      (∀ x y : (C.Omega n).Vec,
        (C.Omega n).inner (hodgeLap C n x) y = (C.Omega n).inner x (hodgeLap C n y)) ∧
      (∀ x : (C.Omega 0).Vec,
        (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) ∧
        0 ≤ (C.Omega 0).inner x (hodgeLap C 0 x) ∧
        (hodgeLap C 0 x = (C.Omega 0).zero ↔ C.d 0 x = (C.Omega 1).zero)) ∧
      (∀ x : (C.Omega (n + 1)).Vec,
        (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
        0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
        (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
          C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero)) ∧
      (∀ (a : (C.Omega n).Vec) (b : (C.Omega (n + 2)).Vec) (h : (C.Omega (n + 1)).Vec),
        hodgeLap C (n + 1) h = (C.Omega (n + 1)).zero →
        (C.Omega (n + 1)).inner (C.d n a) (C.dAdj (n + 1) b) = 0 ∧
        (C.Omega (n + 1)).inner (C.d n a) h = 0 ∧
        (C.Omega (n + 1)).inner (C.dAdj (n + 1) b) h = 0) ∧
      (∀ x : (C.Omega n).Vec, C.d n (hodgeLap C n x) = hodgeLap C (n + 1) (C.d n x)) ∧
      (∀ y : (C.Omega (n + 1)).Vec,
        C.dAdj n (hodgeLap C (n + 1) y) = hodgeLap C n (C.dAdj n y)) := by
  refine ⟨?_, ?_, pc C n, ?_, ?_, ?_⟩
  · intro x y
    cases n with
    | zero =>
      simp only [hodgeLap]
      rw [adj', ← C.adj, (C.Omega 1).inner_symm]
    | succ m =>
      simp only [hodgeLap]
      rw [(C.Omega (m + 1)).inner_add_left, iar, adj', C.adj m (C.dAdj m x) y,
        ← C.adj (m + 1) x (C.d (m + 1) y), (C.Omega (m + 1)).inner_symm x (C.d m (C.dAdj m y)),
        C.adj m (C.dAdj m y) x, (C.Omega m).inner_symm (C.dAdj m y) (C.dAdj m x)]
  · intro x
    have h1 : (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) := by
      simp only [hodgeLap]; rw [← C.adj]
    refine ⟨h1, by rw [h1]; exact (C.Omega 1).inner_nonneg _, ?_, ?_⟩
    · intro h
      rw [h, izr] at h1
      exact ((C.Omega 1).inner_eq_zero_iff _).1 h1.symm
    · intro h
      simp only [hodgeLap]
      rw [h, daz]
  · intro a b h hh
    obtain ⟨-, -, hz⟩ := pc C n h
    obtain ⟨h2, h3⟩ := hz.1 hh
    refine ⟨?_, ?_, ?_⟩
    · rw [← C.adj, C.d_comp_d, izl]
    · rw [C.adj, h3, izr]
    · rw [adj', h2, izr]
  · intro x
    cases n with
    | zero =>
      simp only [hodgeLap]
      rw [C.d_comp_d, daz, (C.Omega 1).zero_add]
    | succ m =>
      simp only [hodgeLap]
      rw [C.d_add, C.d_comp_d, C.d_comp_d, daz, (C.Omega (m + 1 + 1)).zero_add,
        (C.Omega (m + 1 + 1)).add_zero]
  · intro y
    cases n with
    | zero =>
      simp only [hodgeLap]
      rw [C.dAdj_add, dd', (C.Omega 0).zero_add]
    | succ m =>
      simp only [hodgeLap]
      rw [C.dAdj_add, dd', dd', dz, (C.Omega (m + 1)).zero_add, (C.Omega (m + 1)).add_zero]

theorem tl1 (α : Fin 3 → Int) (e : Fin 3) : triLap1 α e = 3 * α e := by
  fin_cases e <;> simp [triLap1, triLap1Up, triLap1Down, triD1Adj, triD1, triD0, triD0Adj] <;> ring

theorem p2 : (∀ f : Fin 3 → Int, triD1 (triD0 f) = 0) ∧
      (∀ (f α : Fin 3 → Int), vec3Inner (triD0 f) α = vec3Inner f (triD0Adj α)) ∧
      (∀ (α : Fin 3 → Int) (c : Int), triD1 α * c = vec3Inner α (triD1Adj c)) ∧
      (∀ f : Fin 3 → Int,
        triLap0 f 0 = (f 0 - f 1) + (f 0 - f 2) ∧
        triLap0 f 1 = (f 1 - f 0) + (f 1 - f 2) ∧
        triLap0 f 2 = (f 2 - f 0) + (f 2 - f 1)) ∧
      (∀ α : Fin 3 → Int,
        triLap1Up α 0 = α 0 - (-α 2 - α 1) ∧
        triLap1Up α 1 = α 1 - (-α 0 - α 2) ∧
        triLap1Up α 2 = α 2 - (-α 1 - α 0) ∧
        triLap1Down α 0 = triD0Adj α 1 - triD0Adj α 0 ∧
        triLap1Down α 1 = triD0Adj α 2 - triD0Adj α 1 ∧
        triLap1Down α 2 = triD0Adj α 0 - triD0Adj α 2) ∧
      (∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e) ∧
      (∀ α : Fin 3 → Int, triLap1 α = (fun _ => 0) ↔ α = (fun _ => 0)) ∧
      (∃ α : Fin 3 → Int, α ≠ (fun _ => 0) ∧ triLap1Down α = (fun _ => 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, tl1, ?_, ?_⟩
  · intro f; simp [triD1, triD0]
  · intro f α; simp [vec3Inner, triD0, triD0Adj]; ring
  · intro α c; simp [vec3Inner, triD1, triD1Adj]; ring
  · intro f; refine ⟨?_, ?_, ?_⟩ <;> simp [triLap0, triD0Adj, triD0] <;> ring
  · intro α
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [triLap1Up, triLap1Down, triD1Adj, triD1, triD0, triD0Adj] <;> ring
  · intro α
    constructor
    · intro h
      funext e
      have h0 : triLap1 α e = 0 := congrFun h e
      rw [tl1] at h0
      show α e = 0
      omega
    · intro h
      funext e
      rw [tl1, h]
      simp
  · refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
    funext e
    fin_cases e <;> simp [triLap1Down, triD0, triD0Adj]

end OMA.P420705

theorem OMA.solution : type_of% @OMA.S_mo_420705.main := by
  exact ⟨fun C n => OMA.P420705.p1 C n, OMA.P420705.p2⟩
