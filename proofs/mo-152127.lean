-- Upstream: statements/mo-152127.lean (declaration OMA.S_mo_152127.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_152127
import Mathlib

open OMA.S_mo_152127

namespace OMA.H152127

lemma small (p v : Nat) (h0 : 0 < v) (hv : v < p) : ¬ p ∣ v := by
  intro h
  have := Nat.le_of_dvd h0 h
  omega

lemma local_dvd (p : Nat) (h5 : 5 ≤ p) (f : KodairaFiber) :
    p ∣ tamagawaOf f ↔ ∃ (n : Nat) (hn : 1 ≤ n), f = .multSplit n hn ∧ p ∣ n := by
  cases f with
  | multSplit n hn =>
    simp only [tamagawaOf]
    constructor
    · intro h; exact ⟨n, hn, rfl, h⟩
    · rintro ⟨m, hm, he, h⟩
      cases he
      exact h
  | _ =>
    refine ⟨fun h => absurd h ?_, fun ⟨_, _, h, _⟩ => by cases h⟩
    simp only [tamagawaOf]
    (try split) <;> (try split_ifs) <;> refine small p _ ?_ ?_ <;> omega

lemma key (p : Nat) (hp : IsPrime p) (h5 : 5 ≤ p) (fibers : List KodairaFiber) :
    p ∣ tamagawaProd fibers ↔
      ∃ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers ∧ p ∣ n := by
  induction fibers with
  | nil =>
    refine ⟨fun h => absurd h ?_, fun ⟨_, _, h, _⟩ => h.elim⟩
    simp only [tamagawaProd]
    refine small p _ ?_ ?_ <;> omega
  | cons f fs ih =>
    simp only [tamagawaProd, InList]
    constructor
    · intro h
      rcases hp.2 _ _ h with h | h
      · obtain ⟨n, hn, he, hd⟩ := (local_dvd p h5 f).mp h
        exact ⟨n, hn, Or.inl he.symm, hd⟩
      · obtain ⟨n, hn, hi, hd⟩ := ih.mp h
        exact ⟨n, hn, Or.inr hi, hd⟩
    · rintro ⟨n, hn, hi | hi, hd⟩
      · exact Dvd.dvd.mul_right ((local_dvd p h5 f).mpr ⟨n, hn, hi.symm, hd⟩) _
      · exact Dvd.dvd.mul_left (ih.mpr ⟨n, hn, hi, hd⟩) _

end OMA.H152127

theorem OMA.solution : type_of% @OMA.S_mo_152127.main := by
  intro p fibers hp h5
  have k := OMA.H152127.key p hp h5 fibers
  refine ⟨?_, ?_, ?_⟩
  · rw [k]
    constructor
    · intro h n hn hi hd; exact h ⟨n, hn, hi, hd⟩
    · rintro h ⟨n, hn, hi, hd⟩; exact h n hn hi hd
  · intro h hd
    obtain ⟨n, hn, hi, hd⟩ := k.mp hd
    exact OMA.H152127.small p n hn (h n hn hi) hd
  · intro h hd
    obtain ⟨n, hn, hi, _⟩ := k.mp hd
    exact h _ hi trivial
