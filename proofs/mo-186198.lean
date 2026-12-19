-- Upstream: statements/mo-186198.lean (declaration OMA.S_mo_186198.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_186198
import Mathlib

open OMA.S_mo_186198

namespace OMA.H_mo_186198

lemma intSum_eq : ∀ (n : ℕ) (f : ℕ → ℤ), intSum n f = ∑ u ∈ Finset.range n, f u
  | 0, f => by simp [intSum]
  | n + 1, f => by rw [intSum, intSum_eq n f, Finset.sum_range_succ]

lemma polyMul_eq (p q : Poly2) (i j : ℕ) :
    polyMul p q i j = ∑ u ∈ Finset.range (i + 1), ∑ v ∈ Finset.range (j + 1),
      p u v * q (i - u) (j - v) := by
  simp only [polyMul, intSum_eq]

lemma polyMul_comm (p q : Poly2) : polyMul p q = polyMul q p := by
  funext i j
  rw [polyMul_eq, polyMul_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_range] at hu
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show i + 1 - 1 - u = i - u by omega, show j + 1 - 1 - v = j - v by omega,
    show i - (i - u) = u by omega, show j - (j - v) = v by omega, mul_comm]

lemma one_mul' (q : Poly2) : polyMul polyOne q = q := by
  funext i j
  rw [polyMul_eq, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp [polyOne]
  · intro b _ hb
    simp [polyOne, hb]
  · intro h
    simp at h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro v _
    simp [polyOne, hb]
  · intro h
    simp at h

lemma zero_mul' (q : Poly2) : polyMul polyZero q = polyZero := by
  funext i j
  simp [polyMul_eq, polyZero]

lemma neg_mul' (p q : Poly2) : polyMul (polyNeg p) q = polyNeg (polyMul p q) := by
  funext i j
  simp [polyMul_eq, polyNeg, Finset.sum_neg_distrib]

lemma xshift (a : ℕ) (p q : Poly2) : polyMul (mulXpow a p) q = mulXpow a (polyMul p q) := by
  funext i j
  simp only [polyMul_eq, mulXpow]
  split_ifs with h
  · rw [show i + 1 = a + (i - a + 1) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun u hu => by
      rw [Finset.mem_range] at hu
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg (by omega), zero_mul]), zero_add]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [if_pos (by omega), show a + u - a = u by omega, show i - (a + u) = i - a - u by omega]
  · apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_range] at hu
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (by omega), zero_mul]

lemma yshift (b : ℕ) (p q : Poly2) : polyMul (mulYpow b p) q = mulYpow b (polyMul p q) := by
  funext i j
  simp only [polyMul_eq, mulYpow]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [show j + 1 = b + (j - b + 1) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun v hv => by
      rw [Finset.mem_range] at hv
      rw [if_neg (by omega), zero_mul]), zero_add]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [if_pos (by omega), show b + v - b = v by omega, show j - (b + v) = j - b - v by omega]
  · apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.mem_range] at hv
    rw [if_neg (by omega), zero_mul]

lemma xx (a c : ℕ) (p q : Poly2) :
    polyMul (mulXpow a p) (mulXpow c q) = mulXpow (a + c) (polyMul p q) := by
  rw [xshift, polyMul_comm, xshift, polyMul_comm]
  funext i j
  simp only [mulXpow]
  split_ifs <;> first | omega | rfl | rw [show i - a - c = i - (a + c) by omega]

lemma xinj (a : ℕ) (p q : Poly2) (h : mulXpow a p = mulXpow a q) : p = q := by
  funext i j
  have := congrFun (congrFun h (i + a)) j
  simpa [mulXpow] using this

lemma x_add (a : ℕ) (p q : Poly2) :
    mulXpow a (polyAdd p q) = polyAdd (mulXpow a p) (mulXpow a q) := by
  funext i j
  simp only [mulXpow, polyAdd]
  split_ifs <;> simp

lemma x_zero (a : ℕ) : mulXpow a polyZero = polyZero := by
  funext i j
  simp only [mulXpow, polyZero]
  split_ifs <;> rfl

lemma x_sum (a : ℕ) (f : ℕ → Poly2) : ∀ n,
    mulXpow a (polySumRange n f) = polySumRange n (fun t => mulXpow a (f t))
  | 0 => by simp [polySumRange, x_zero]
  | n + 1 => by rw [polySumRange, polySumRange, x_add, x_sum a f n]

lemma hartogs (p q : Poly2) (a b : ℕ) (hp : IsPoly2 p) (h : mulYpow b p = mulXpow a q) :
    IsPoly2 (fun i j => p (i + a) j) ∧ mulXpow a (fun i j => p (i + a) j) = p ∧
      mulYpow b (fun i j => p (i + a) j) = q := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hp
    exact ⟨d, fun i j hij => hd _ _ (by omega)⟩
  · funext i j
    simp only [mulXpow]
    split_ifs with hi
    · rw [Nat.sub_add_cancel hi]
    · have := congrFun (congrFun h i) (j + b)
      simp only [mulYpow, mulXpow, if_neg hi, if_pos (show b ≤ j + b by omega),
        Nat.add_sub_cancel] at this
      exact this.symm
  · funext i j
    have := congrFun (congrFun h (i + a)) j
    simp only [mulYpow, mulXpow, if_pos (show a ≤ i + a by omega), Nat.add_sub_cancel] at this
    simp only [mulYpow]
    exact this

lemma polyMatMul_zero {m k n : ℕ} :
    polyMatMul (fun (_ : Fin m) (_ : Fin k) => polyZero) (fun (_ : Fin k) (_ : Fin n) => polyZero)
      = fun _ _ => polyZero := by
  funext i j
  simp only [polyMatMul, zero_mul', dite_eq_ite, ite_self]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polySumRange, ih]
    funext a b
    simp [polyAdd, polyZero]

def zeroCx : StrictlyPerfectComplex 2 where
  rk := fun k => if k.val = 1 then 2 else 1
  d0 := fun _ _ _ => polyZero
  d1 := fun _ _ _ => polyZero
  glue := fun _ _ _ => ⟨0, rfl⟩
  comp0 := fun _ _ i j => congrFun (congrFun polyMatMul_zero i) j
  comp1 := fun _ _ i j => congrFun (congrFun polyMatMul_zero i) j

lemma mul_one' (p : Poly2) : polyMul p polyOne = p := by
  rw [polyMul_comm, one_mul']

lemma mul_zero' (p : Poly2) : polyMul p polyZero = polyZero := by
  rw [polyMul_comm, zero_mul']

lemma mul_neg' (p q : Poly2) : polyMul p (polyNeg q) = polyNeg (polyMul p q) := by
  rw [polyMul_comm, neg_mul', polyMul_comm]

lemma zero_add' (p : Poly2) : polyAdd polyZero p = p := by
  funext i j
  simp [polyAdd, polyZero]

lemma add_zero' (p : Poly2) : polyAdd p polyZero = p := by
  funext i j
  simp [polyAdd, polyZero]

lemma hX : polyX = mulXpow 1 polyOne := by
  funext i j
  simp only [polyX, mulXpow, polyOne]
  split_ifs <;> first | rfl | omega

lemma hY : polyY = mulYpow 1 polyOne := by
  funext i j
  simp only [polyY, mulYpow, polyOne]
  split_ifs <;> first | rfl | omega

lemma d_eq {L : ℕ} (F : StrictlyPerfectComplex L) : F.d0 = F.d1 := by
  funext k i j
  obtain ⟨a, h⟩ := F.glue k i j
  exact xinj a _ _ h

lemma fib_eq {L : ℕ} (F : StrictlyPerfectComplex L) : fiberAt0_1 F = fiberAt0_2 F := by
  funext k i j
  simp only [fiberAt0_1, fiberAt0_2, d_eq F]

end OMA.H_mo_186198

open OMA.H_mo_186198

theorem OMA.solution : type_of% @OMA.S_mo_186198.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q a b hp _ h
    obtain ⟨h1, h2, h3⟩ := hartogs p q a b hp h
    refine ⟨_, h1, h2, h3, fun h' e1 _ => ?_⟩
    funext i j
    rw [← e1]
    simp [mulXpow]
  · intro r B
    have hG := fun i j => hartogs (B.Gx i j) (B.Gy i j) B.ax B.by_ (B.Gx_poly i j) (B.agree i j)
    have hI := fun i j => hartogs (B.invGx i j) (B.invGy i j) B.invAx B.invBy
      (B.invGx_poly i j) (B.invAgree i j)
    refine ⟨fun i j u v => B.Gx i j (u + B.ax) v, fun i j u v => B.invGx i j (u + B.invAx) v,
      fun i j => ⟨(hG i j).1, (hI i j).1⟩, fun i j => (hG i j).2, fun i j => (hI i j).2, ?_, ?_⟩
    · funext i j
      apply xinj (B.ax + B.invAx)
      have hm := congrFun (congrFun B.mulInv i) j
      beta_reduce at hm
      rw [← hm]
      unfold polyMatMul
      rw [x_sum]
      congr 1
      funext t
      split_ifs with ht
      · rw [← xx, (hG i ⟨t, ht⟩).2.1, (hI ⟨t, ht⟩ j).2.1]
      · exact x_zero _
    · funext i j
      apply xinj (B.invAx + B.ax)
      have hm := congrFun (congrFun B.invMul i) j
      beta_reduce at hm
      rw [← hm]
      unfold polyMatMul
      rw [x_sum]
      congr 1
      funext t
      split_ifs with ht
      · rw [← xx, (hI i ⟨t, ht⟩).2.1, (hG ⟨t, ht⟩ j).2.1]
      · exact x_zero _
  · intro L F
    refine ⟨d_eq F, fib_eq F, fun Φ => by rw [fib_eq F]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i j
      fin_cases i
      fin_cases j
      simp [polyMatMul, polySumRange, koszulD1, koszulD2, one_mul', mul_neg', zero_add', hX,
          hY, xshift, yshift]
      (funext a b; simp [polyAdd, polyZero, polyNeg, mulXpow, mulYpow, polyOne])
      split_ifs <;> omega
    · funext i j
      fin_cases i
      fin_cases j
      simp [polyMatMul, polySumRange, koszulD1, koszulHx0, polyMatId, mul_one', mul_zero',
          zero_add', add_zero', hX, hY]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [polyMatMul, polySumRange, koszulD1, koszulD2,
          koszulHx0, koszulHx1, polyMatId, one_mul', mul_one', zero_mul', mul_zero', zero_add',
          add_zero', hX, hY] <;> (funext a b; simp [polyAdd, polyZero, polyNeg, mulXpow,
          mulYpow, polyOne])
    · funext i j
      fin_cases i
      fin_cases j
      simp [polyMatMul, polySumRange, koszulD2, koszulHx1, polyMatId, one_mul', zero_mul',
          mul_neg', zero_add', hX, hY]
      (funext a b; simp [polyAdd, polyZero, polyNeg, mulXpow, polyOne])
    · funext i j
      fin_cases i
      fin_cases j
      simp [polyMatMul, polySumRange, koszulD1, koszulHy0, polyMatId, mul_one', mul_zero',
          zero_add', add_zero', hX, hY]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [polyMatMul, polySumRange, koszulD1, koszulD2,
          koszulHy0, koszulHy1, polyMatId, one_mul', mul_one', zero_mul', mul_zero', mul_neg',
          zero_add', add_zero', hX, hY] <;> (funext a b; simp [polyAdd, polyZero, polyNeg,
          mulXpow, mulYpow, polyOne])
    · funext i j
      fin_cases i
      fin_cases j
      simp [polyMatMul, polySumRange, koszulD2, koszulHy1, polyMatId, one_mul', zero_mul',
          neg_mul', mul_neg', zero_add', add_zero', hX, hY]
      (funext a b; simp [polyNeg, mulYpow, polyOne])
    · intro i j
      fin_cases i <;> simp [eval0, koszulD2, polyNeg, polyY, polyX]
    · intro i j
      fin_cases j <;> simp [eval0, koszulD1, polyY, polyX]
  · intro matRank hz
    refine ⟨by norm_num, ?_, ?_, ?_, rfl⟩
    · rintro ⟨F, h1, h2⟩
      rw [fib_eq F] at h1
      rw [h1] at h2
      simp at h2
    · refine ⟨zeroCx, ?_, ?_⟩
      · show fiberBetti2 1 2 1 (matRank (fiberAt0_1 zeroCx ⟨0, by decide⟩))
          (matRank (fiberAt0_1 zeroCx ⟨1, by decide⟩)) = (1, 2, 1)
        rw [hz (fiberAt0_1 zeroCx ⟨0, by decide⟩) (fun _ _ => rfl),
          hz (fiberAt0_1 zeroCx ⟨1, by decide⟩) (fun _ _ => rfl)]
        rfl
      · show fiberBetti2 1 2 1 (matRank (fiberAt0_2 zeroCx ⟨0, by decide⟩))
          (matRank (fiberAt0_2 zeroCx ⟨1, by decide⟩)) = (1, 2, 1)
        rw [hz (fiberAt0_2 zeroCx ⟨0, by decide⟩) (fun _ _ => rfl),
          hz (fiberAt0_2 zeroCx ⟨1, by decide⟩) (fun _ _ => rfl)]
        rfl
    · rintro ⟨F, h1, h2⟩
      rw [fib_eq F] at h1
      rw [h1] at h2
      simp at h2
