-- Upstream: statements/mo-509263.lean (declaration OMA.S_mo_509263.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_509263
import Mathlib

open OMA.S_mo_509263

namespace SB509263

lemma mulz (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h' := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h'
  exact h'.symm

def nsm (R : CommRingData) : ℕ → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | n + 1, a => R.add (nsm R n a) a

def zsm (R : CommRingData) : ℤ → R.Carrier → R.Carrier
  | Int.ofNat n, a => nsm R n a
  | Int.negSucc n, a => R.neg (nsm R (n + 1) a)

def toCR (R : CommRingData) : CommRing R.Carrier where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]
    exact mulz R a
  mul_zero := fun a => mulz R a
  nsmul := nsm R
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsm R
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

lemma key (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  rcases k with _ | k
  · rfl
  · rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]

lemma len (m : ℕ) : (upperPairsAux m).length = skewDim m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [upperPairsAux, List.length_append, List.length_map, List.length_range, ih]
    unfold skewDim
    rw [Nat.add_sub_cancel]
    exact key k

lemma mem (m : ℕ) : ∀ p : Nat × Nat, p ∈ upperPairsAux m → p.1 < p.2 ∧ p.2 < m := by
  induction m with
  | zero => intro p hp; simp [upperPairsAux] at hp
  | succ k ih =>
    intro p hp
    rw [upperPairsAux, List.mem_append] at hp
    rcases hp with h | h
    · have := ih p h
      omega
    · rw [List.mem_map] at h
      obtain ⟨i, hi, rfl⟩ := h
      rw [List.mem_range] at hi
      exact ⟨hi, Nat.lt_succ_self k⟩

lemma isa_add {n : ℕ} (f g : Fin n → Int) : ∀ m (hm : m ≤ n),
    intSumAux (fun j => f j + g j) m hm = intSumAux f m hm + intSumAux g m hm
  | 0, _ => by simp [intSumAux]
  | m + 1, hm => by
    simp only [intSumAux]
    rw [isa_add f g m (Nat.le_of_succ_le hm)]
    ring

lemma isa_zero {n : ℕ} : ∀ m (hm : m ≤ n), intSumAux (fun _ : Fin n => (0 : Int)) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [intSumAux]
    rw [isa_zero m (Nat.le_of_succ_le hm)]
    simp

lemma isa_single {n : ℕ} (f : Fin n → Int) (j0 : Fin n) (hf : ∀ j, j ≠ j0 → f j = 0) :
    ∀ m (hm : m ≤ n), intSumAux f m hm = if j0.val < m then f j0 else 0
  | 0, _ => by simp [intSumAux]
  | m + 1, hm => by
    simp only [intSumAux]
    rw [isa_single f j0 hf m (Nat.le_of_succ_le hm)]
    by_cases h : j0.val = m
    · have e : (⟨m, hm⟩ : Fin n) = j0 := Fin.ext h.symm
      rw [e]
      simp [h]
    · rw [hf ⟨m, hm⟩ (fun e => h (by rw [← e]))]
      by_cases h2 : j0.val < m
      · simp [h2, show j0.val < m + 1 by omega]
      · simp [h2, show ¬ j0.val < m + 1 by omega]

lemma keyev {m : ℕ} (K : AffineKilling m) (x v : Fin m → Int) (i : Fin m) :
    evalAffineKilling K (fun j => x j + v j) i =
      evalAffineKilling K x i + intSumAux (fun j => K.rot i j * v j) m (Nat.le_refl m) := by
  unfold evalAffineKilling
  rw [show (fun j => K.rot i j * (x j + v j)) = (fun j => K.rot i j * x j + K.rot i j * v j)
    from funext fun j => mul_add _ _ _, isa_add]
  ring

lemma per_iff {m : ℕ} (K : AffineKilling m) : IsTorusPeriodic K ↔ ∀ i j : Fin m, K.rot i j = 0 := by
  constructor
  · intro hp i j
    have := hp (fun _ => 0) (fun l => if l = j then 1 else 0) i
    rw [keyev, isa_single _ j (fun l hl => by simp [hl])] at this
    simpa [j.isLt] using this
  · intro h0 x v i
    rw [keyev, show (fun j => K.rot i j * v j) = fun _ => (0 : Int)
      from funext fun j => by rw [h0 i j, zero_mul], isa_zero, add_zero]

end SB509263

open SB509263

theorem OMA.solution : type_of% @OMA.S_mo_509263.main := by
  refine ⟨fun m => ⟨len m, mem m, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold skewDim maxSymDim
    rcases m with _ | k
    · rfl
    · rw [Nat.add_sub_cancel, show (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
      omega
  · exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  · intro hm
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    unfold maxSymDim
    nlinarith
  · intro R Idx K i j k
    letI := toCR R
    have h1 : ∀ a b c, K.T a b c + K.T a c b = 0 := K.killing_skew
    have h2 : ∀ a b c, K.T a b c + -K.T b a c = K.C a b c := K.ricci_comm
    have h4 : ∀ a b c, K.C a b c + K.C b c a + K.C c a b = 0 := K.bianchi1
    have m2 : K.T i j k + K.T i j k = K.C k j i + K.C k j i := by
      linear_combination 2 * h2 k j i + h4 i j k + h2 i j k + h2 j k i + h2 k i j + h1 i j k +
        h1 j i k - h1 k j i
    exact ⟨m2, fun hc => hc _ _ m2⟩
  · intro R Idx g hg k0 i j k l
    letI := toCR R
    have e : ∀ a b c d, constCurvRiem R g k0 a b c d = k0 * (g a c * g b d - g a d * g b c) :=
      fun _ _ _ _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show constCurvRiem R g k0 i j k l + constCurvRiem R g k0 j i k l = 0
      rw [e, e]
      ring
    · show constCurvRiem R g k0 i j k l + constCurvRiem R g k0 i j l k = 0
      rw [e, e]
      ring
    · rw [e, e, hg k i, hg l j, hg k j, hg l i]
      ring
    · show constCurvRiem R g k0 i j k l + constCurvRiem R g k0 i k l j +
        constCurvRiem R g k0 i l j k = 0
      rw [e, e, e, hg k j, hg l k, hg l j]
      ring
    · show k0 * (g i i * g j j - g i j * g j i) = k0 * (g i i * g j j - g i j * g i j)
      rw [hg j i]
  · intro m
    refine ⟨per_iff, fun hm => ?_⟩
    let K : AffineKilling m :=
      { trans := fun _ => 0
        rot := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0
        rot_skew := by intro i j; split_ifs <;> omega }
    refine ⟨K, fun hp => ?_⟩
    have := (per_iff K).1 hp ⟨0, by omega⟩ ⟨1, by omega⟩
    simp [K] at this
