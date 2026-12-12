-- Upstream: statements/mo-290333.lean (declaration OMA.S_mo_290333.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_290333
import Mathlib

open OMA.S_mo_290333

theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k _ mulL actL d aug HomL
  refine ⟨fun x => rfl, fun x => ⟨fun h => ⟨(x.2, 0), Prod.ext (congrArg Prod.snd h).symm rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩,
    fun x => rfl, fun x => ⟨fun h => ⟨(x.2, 0), Prod.ext h.symm rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩,
    fun v => ⟨(v, 0), rfl⟩, ?_, ?_⟩
  · intro f x
    have h := f.2.2 (0, 1) (x.1, 0)
    have e : mulL (0, 1) (x.1, 0) = d x := Prod.ext (zero_mul _) (by show (0 : k) * 0 + 1 * x.1 = x.1; ring)
    rw [e] at h
    rw [h]
    show (0 : k) * _ = 0
    exact zero_mul _
  · intro phi
    refine ⟨fun p q h => ?_, fun hs => ?_⟩
    · ext n
      have h1 : (1 : k) * p.coeff n = 1 * q.coeff n := congrArg (fun F => (F n).1 (1, 0)) h
      simpa using h1
    · obtain ⟨p, hp⟩ := hs fun _ => (⟨fun x => x.1, ⟨fun x y => rfl, fun r x => rfl⟩⟩ : HomL)
      have h2 : (1 : k) * p.coeff (p.natDegree + 1) = 1 := congrArg (fun G => (G (p.natDegree + 1)).1 (1, 0)) hp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero] at h2
      exact zero_ne_one h2
