-- Upstream: statements/mo-320325.lean (declaration OMA.S_mo_320325.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_320325
import Mathlib

open OMA.S_mo_320325

namespace OMA.P_mo_320325

def L : List Nat := [1, 12, 32, 66, 77, 220, 352, 462, 495, 560, 792, 1287, 1638, 1728, 2079,
  2112, 2860, 4004, 4224, 4752, 4928, 8008, 8085, 8800, 9152, 9504, 11011, 11088, 11232, 13728,
  14014, 21021, 21450, 23100, 27027, 27456, 28314, 32032, 35750, 36036, 36960, 41184, 43680,
  45045, 45760, 48048, 48114, 54912, 55055, 57344, 63206, 66528, 75504, 82368, 84942, 90090,
  91520, 96096, 99099, 100672, 112112, 112320, 132132, 133056]

def chk : Bool := (List.range 9).all fun x0 =>
  decide (134805 < d6WeylDim (x0, 0, 0, 0, 0, 0)) || (List.range 4).all fun x1 =>
  decide (134805 < d6WeylDim (x0, x1, 0, 0, 0, 0)) || (List.range 3).all fun x2 =>
  decide (134805 < d6WeylDim (x0, x1, x2, 0, 0, 0)) || (List.range 3).all fun x3 =>
  decide (134805 < d6WeylDim (x0, x1, x2, x3, 0, 0)) || (List.range 5).all fun x4 =>
  decide (134805 < d6WeylDim (x0, x1, x2, x3, x4, 0)) || (List.range 5).all fun x5 =>
  decide (134805 < d6WeylDim (x0, x1, x2, x3, x4, x5)) ||
      L.contains (d6WeylDim (x0, x1, x2, x3, x4, x5))

set_option maxHeartbeats 0 in
theorem chk_true : chk = true := by decide

theorem evalMono (r a b : D6Weight) (h : D6WeightLE a b) :
    evalD6Root r a ≤ evalD6Root r b := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold evalD6Root
  gcongr

theorem prodMono (a b : D6Weight) (h : D6WeightLE a b) :
    ∀ rs : List D6Weight, prodD6Roots rs a ≤ prodD6Roots rs b
  | [] => le_refl _
  | r :: rest => by
    simp only [prodD6Roots]
    exact Nat.mul_le_mul (evalMono r a b h) (prodMono a b h rest)

theorem dimMono (a b : D6Weight) (h : D6WeightLE a b) : d6WeylDim a ≤ d6WeylDim b :=
  Nat.div_le_div_right (prodMono a b h _)

theorem key (a : D6Weight) (h : d6WeylDim a ≤ 134805) : d6WeylDim a ∈ L := by
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := a
  have b0 : x0 < 9 := by
    by_contra hc
    have := dimMono (9, 0, 0, 0, 0, 0) (x0, x1, x2, x3, x4, x5)
      ⟨by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have e : d6WeylDim (9, 0, 0, 0, 0, 0) = 136136 := by decide
    omega
  have b1 : x1 < 4 := by
    by_contra hc
    have := dimMono (0, 4, 0, 0, 0, 0) (x0, x1, x2, x3, x4, x5)
      ⟨Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have e : d6WeylDim (0, 4, 0, 0, 0, 0) = 222156 := by decide
    omega
  have b2 : x2 < 3 := by
    by_contra hc
    have := dimMono (0, 0, 3, 0, 0, 0) (x0, x1, x2, x3, x4, x5)
      ⟨Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have e : d6WeylDim (0, 0, 3, 0, 0, 0) = 428064 := by decide
    omega
  have b3 : x3 < 3 := by
    by_contra hc
    have := dimMono (0, 0, 0, 3, 0, 0) (x0, x1, x2, x3, x4, x5)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, Nat.zero_le _, Nat.zero_le _⟩
    have e : d6WeylDim (0, 0, 0, 3, 0, 0) = 2550548 := by decide
    omega
  have b4 : x4 < 5 := by
    by_contra hc
    have := dimMono (0, 0, 0, 0, 5, 0) (x0, x1, x2, x3, x4, x5)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega, Nat.zero_le _⟩
    have e : d6WeylDim (0, 0, 0, 0, 5, 0) = 151008 := by decide
    omega
  have b5 : x5 < 5 := by
    by_contra hc
    have := dimMono (0, 0, 0, 0, 0, 5) (x0, x1, x2, x3, x4, x5)
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by dsimp only; omega⟩
    have e : d6WeylDim (0, 0, 0, 0, 0, 5) = 151008 := by decide
    omega
  have hc := chk_true
  unfold chk at hc
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hc
  rcases hc x0 b0 with c | hc
  · exact absurd h (not_le.mpr (lt_of_lt_of_le c (dimMono _ _
      ⟨le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)))
  rcases hc x1 b1 with c | hc
  · exact absurd h (not_le.mpr (lt_of_lt_of_le c (dimMono _ _
      ⟨le_refl _, le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)))
  rcases hc x2 b2 with c | hc
  · exact absurd h (not_le.mpr (lt_of_lt_of_le c (dimMono _ _
      ⟨le_refl _, le_refl _, le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)))
  rcases hc x3 b3 with c | hc
  · exact absurd h (not_le.mpr (lt_of_lt_of_le c (dimMono _ _
      ⟨le_refl _, le_refl _, le_refl _, le_refl _, Nat.zero_le _, Nat.zero_le _⟩)))
  rcases hc x4 b4 with c | hc
  · exact absurd h (not_le.mpr (lt_of_lt_of_le c (dimMono _ _
      ⟨le_refl _, le_refl _, le_refl _, le_refl _, le_refl _, Nat.zero_le _⟩)))
  rcases hc x5 b5 with c | c
  · omega
  · exact c

theorem notL (n : Nat) (hn : n ∉ L) (hb : n ≤ 134805) (a : D6Weight) : d6WeylDim a ≠ n := by
  intro h
  exact hn (h ▸ key a (h ▸ hb))

theorem pairL : L.all (fun x => !(L.contains (134805 - x))) = true := by decide

def sub (g : ConcreteLieAlgebra) (I : ConcreteLieIdeal g) (M : ConcreteLieModule g) :
    ConcreteLieSubmodule M where
  mem := IsIdealInvariant I M
  zero_mem := fun x _ => M.act_zero_right x
  add_mem := by
    intro u v hu hv x hx
    rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
  neg_mem := by
    intro v hv x hx
    rw [M.act_neg_right, hv x hx]
    have := M.vadd_neg M.vzero
    rw [M.vadd_comm, M.vadd_zero] at this
    exact this
  act_mem := by
    intro x v hv y hy
    have hb := M.act_bracket x y v
    rw [hv _ (I.bracket_mem x hy), hv y hy, M.act_zero_right, M.vadd_comm, M.vadd_zero] at hb
    have e := M.vadd_neg (M.act y (M.act x v))
    rw [← hb, M.vadd_zero] at e
    exact e

end OMA.P_mo_320325

open OMA.P_mo_320325 in
theorem OMA.solution : type_of% @OMA.S_mo_320325.main := by
  refine ⟨?_, dimMono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g I M
    refine ⟨⟨sub g I M, fun v => Iff.rfl⟩, ?_⟩
    rintro hirr ⟨v, hv0, hvI⟩ x hx w
    rcases hirr (sub g I M) with h | h
    · exact absurd (h v hvI) hv0
    · exact h w x hx
  · exact notL _ (by decide) (by norm_num)
  · intro a b h
    have ha := key a (by omega)
    have hb := key b (by omega)
    have := List.all_eq_true.mp pairL _ ha
    have e : 134805 - d6WeylDim a = d6WeylDim b := by omega
    rw [e] at this
    simp [List.contains_iff_mem, hb] at this
  · intro a
    exact ⟨notL _ (by decide) (by norm_num) a, notL _ (by decide) (by norm_num) a,
      notL _ (by decide) (by norm_num) a, notL _ (by decide) (by norm_num) a⟩
  · constructor <;> decide
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
