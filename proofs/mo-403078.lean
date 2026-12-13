-- Upstream: statements/mo-403078.lean (declaration OMA.S_mo_403078.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_403078
import Mathlib

open OMA.S_mo_403078

namespace SB403078

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

lemma dif (n : ℕ) (v : Fin (n + 1) → E) (i : Fin n) : differences n v i = v i.succ - v 0 := rfl
lemma dup0 (n : ℕ) (v : Fin (n + 1) → E) : duplicate n v 0 = v 0 := rfl
lemma dupS (n : ℕ) (v : Fin (n + 1) → E) (j : Fin (n + 1)) : duplicate n v j.succ = v j := rfl
lemma step (n : ℕ) (v : Fin (n + 2) → E) :
    stepDifference n v = v (0 : Fin (n + 1)).succ - v 0 := rfl

end SB403078

open SB403078

theorem OMA.solution : type_of% @OMA.S_mo_403078.main := by
  intro E _ _ n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    refine ⟨Fin.cons 0 w, ?_⟩
    funext i
    rw [dif]
    simp
  · ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨v 0, ?_⟩
      funext j
      refine Fin.cases rfl (fun i => ?_) j
      have := congrFun h i
      rw [dif] at this
      show v 0 = v i.succ
      exact (sub_eq_zero.1 this).symm
    · rintro ⟨e, rfl⟩
      funext i
      rw [dif]
      exact sub_self e
  · intro e
    refine ⟨Fin.cons 0 (fun _ => e), ?_⟩
    rw [step]
    simp
  · ext w
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      rw [step] at h
      refine ⟨fun j => w j.succ, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      show w (0 : Fin (n + 1)).succ = w 0
      exact sub_eq_zero.1 h
    · rintro ⟨v, rfl⟩
      rw [step, dupS, dup0, sub_self]
  · intro v
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [dif, dupS, dup0, sub_self]
      rfl
    · rw [dif, dupS, dup0]
      rfl
  · intro F _ _ A v i
    rw [dif, dif, map_sub]
