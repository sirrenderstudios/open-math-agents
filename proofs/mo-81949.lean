-- Upstream: statements/mo-81949.lean (declaration OMA.S_mo_81949.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_81949
import Mathlib

namespace OMA.S_mo_81949.Helpers

lemma add_zero' (R : OMA.S_mo_81949.CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma neg_zero' (R : OMA.S_mo_81949.CommRing) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rwa [add_zero'] at h

lemma neg_neg' (R : OMA.S_mo_81949.CommRing) (b : R.Carrier) : R.neg (R.neg b) = b := by
  calc R.neg (R.neg b) = R.add (R.neg (R.neg b)) (R.add (R.neg b) b) := by
        rw [R.add_left_neg, add_zero']
    _ = b := by rw [← R.add_assoc, R.add_left_neg, R.zero_add]

lemma mem_iff_of_rel (R : OMA.S_mo_81949.CommRing) (I : OMA.S_mo_81949.Ideal R)
    (a b : R.Carrier) (h : OMA.S_mo_81949.QuotRel I a b) : I.mem a = I.mem b := by
  apply propext
  constructor
  · intro ha
    have h1 := I.add_mem (I.neg_mem ha) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    have h2 := I.neg_mem h1
    rwa [neg_neg'] at h2
  · intro hb
    have h1 := I.add_mem h hb
    rwa [R.add_assoc, R.add_left_neg, add_zero'] at h1

lemma quot_zero_iff (R : OMA.S_mo_81949.CommRing) (I : OMA.S_mo_81949.Ideal R)
    (a : R.Carrier) : OMA.S_mo_81949.quotMk I a = OMA.S_mo_81949.quotMk I R.zero ↔ I.mem a := by
  constructor
  · intro h
    have h2 := congrArg (Quot.lift (fun y => I.mem y) (mem_iff_of_rel R I)) h
    have h3 : I.mem a = I.mem R.zero := h2
    rw [h3]
    exact I.zero_mem
  · intro h
    apply Quot.sound
    show I.mem (R.add a (R.neg R.zero))
    rwa [neg_zero', add_zero']

lemma pow_val (R : OMA.S_mo_81949.CommRing) (sys : OMA.S_mo_81949.DivisorSystem R)
    (i : sys.Index) (x : R.Carrier) (hx : sys.valGe i x 1) :
    ∀ n : ℕ, sys.valGe i (OMA.S_mo_81949.CommRing.pow R x n) n
  | 0 => sys.valGe_zero_exp i _
  | n + 1 => sys.valGe_mul_ge i _ _ n 1 (pow_val R sys i x hx n) hx

lemma val_of_pow (R : OMA.S_mo_81949.CommRing) (sys : OMA.S_mo_81949.DivisorSystem R)
    (i : sys.Index) (x : R.Carrier) :
    ∀ n : ℕ, sys.valGe i (OMA.S_mo_81949.CommRing.pow R x n) 1 → sys.valGe i x 1
  | 0, h => by
    have := sys.valGe_one i 1 h
    omega
  | n + 1, h => by
    rcases sys.valGe_prime i _ _ h with h1 | h1
    · exact val_of_pow R sys i x n h1
    · exact h1

lemma coeff_le_sum {I : Type} (D : OMA.S_mo_81949.EffDivisor I) (i : I) (hi : 0 < D.coeff i) :
    D.coeff i ≤ (D.support.map D.coeff).sum := by
  have hm := D.mem_support i hi
  exact List.le_sum_of_mem (List.mem_map_of_mem hm)

lemma radical_iff (R : OMA.S_mo_81949.CommRing) (sys : OMA.S_mo_81949.DivisorSystem R)
    (D : OMA.S_mo_81949.EffDivisor sys.Index) (x : R.Carrier) :
    OMA.S_mo_81949.radical (OMA.S_mo_81949.divisorialIdeal sys D) x ↔
      (OMA.S_mo_81949.divisorialIdeal sys (OMA.S_mo_81949.EffDivisor.red D)).mem x := by
  constructor
  · rintro ⟨k, hk, hmem⟩ i
    show sys.valGe i x (Nat.min (D.coeff i) 1)
    by_cases hc : D.coeff i = 0
    · rw [hc]
      exact sys.valGe_zero_exp i x
    · have h1 : Nat.min (D.coeff i) 1 = 1 := by
        simp only [Nat.min_def]; split_ifs <;> omega
      rw [h1]
      apply val_of_pow R sys i x k
      exact sys.valGe_mono i _ (by omega) (hmem i)
  · intro hx
    refine ⟨(D.support.map D.coeff).sum + 1, by omega, ?_⟩
    intro i
    by_cases hc : D.coeff i = 0
    · rw [hc]
      exact sys.valGe_zero_exp i _
    · have h1 : Nat.min (D.coeff i) 1 = 1 := by
        simp only [Nat.min_def]; split_ifs <;> omega
      have hxi : sys.valGe i x 1 := by
        have := hx i
        change sys.valGe i x (Nat.min (D.coeff i) 1) at this
        rwa [h1] at this
      have hle := coeff_le_sum D i (by omega)
      exact sys.valGe_mono i _ (by omega) (pow_val R sys i x hxi _)

lemma nilp_iff (R : OMA.S_mo_81949.CommRing) (I : OMA.S_mo_81949.Ideal R) (x : R.Carrier) :
    OMA.S_mo_81949.IsNilpotentMod I x ↔ OMA.S_mo_81949.radical I x := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (quot_zero_iff R I _).mp h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (quot_zero_iff R I _).mpr h⟩

lemma redred {I : Type} (D : OMA.S_mo_81949.EffDivisor I) (i : I) :
    (OMA.S_mo_81949.EffDivisor.red (OMA.S_mo_81949.EffDivisor.red D)).coeff i =
      (OMA.S_mo_81949.EffDivisor.red D).coeff i := by
  show Nat.min (Nat.min (D.coeff i) 1) 1 = Nat.min (D.coeff i) 1
  simp only [Nat.min_def]
  split_ifs <;> omega

lemma reduced (R : OMA.S_mo_81949.CommRing) (sys : OMA.S_mo_81949.DivisorSystem R)
    (D : OMA.S_mo_81949.EffDivisor sys.Index) :
    OMA.S_mo_81949.IsReducedQuot R
      (OMA.S_mo_81949.divisorialIdeal sys (OMA.S_mo_81949.EffDivisor.red D)) := by
  intro x hx
  rw [quot_zero_iff]
  have h := (radical_iff R sys _ x).mp ((nilp_iff R _ x).mp hx)
  intro i
  have := h i
  rwa [redred] at this

end OMA.S_mo_81949.Helpers

open OMA.S_mo_81949 OMA.S_mo_81949.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_81949.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R sys D₁ D₂ hle x hx i
    exact sys.valGe_mono i x (hle i) (hx i)
  · intro R sys D₁ D₂ x y hx hy i
    exact sys.valGe_mul_ge i x y _ _ (hx i) (hy i)
  · intro R sys f D hw x
    constructor
    · intro hx
      exact hw.2 x hx
    · rintro ⟨q, rfl⟩ i
      have := sys.valGe_mul_ge i q f 0 _ (sys.valGe_zero_exp i q) (hw.1 i)
      rwa [Nat.zero_add] at this
  · intro R sys i
    refine ⟨fun h => ?_, fun x y h => sys.valGe_prime i x y h⟩
    have := sys.valGe_one i 1 h
    omega
  · intro R sys D x
    exact radical_iff R sys D x
  · intro R sys D
    exact reduced R sys D
  · intro R sys D x
    rw [nilp_iff]
    exact radical_iff R sys D x
  · intro R sys D
    refine ⟨fun i => ?_, fun x => ?_⟩
    · show Nat.min (D.coeff i) 1 ≤ D.coeff i
      exact Nat.min_le_left _ _
    · constructor
      · intro h i
        have := h i
        rwa [redred] at this
      · intro h i
        have := h i
        rwa [← redred] at this
  · refine ⟨fun h => ?_, reduced intRing intTwoSystem doublePointDivisor⟩
    have h2 := h (2 : Int) ⟨2, by norm_num, ?_⟩
    · obtain ⟨q, hq⟩ := (quot_zero_iff intRing _ _).mp h2 ()
      change (2 : Int) = 2 ^ 2 * q at hq
      omega
    · apply (quot_zero_iff intRing _ _).mpr
      intro i
      refine ⟨1, ?_⟩
      rfl
