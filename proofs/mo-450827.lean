import OMAStatements.S_mo_450827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450827.main := by
  intro k A _ _ _ I p hker hnil
  have hmemI : ∀ x : A, x ∈ I ↔ p x = 0 := fun x => by rw [← hker, RingHom.mem_ker]; rfl
  have hunit : ∀ a : A, IsUnit a ↔ p a ≠ 0 := by
    intro a
    constructor
    · intro h; exact (h.map p).ne_zero
    · intro h
      have hr : IsNilpotent (a - algebraMap k A (p a)) :=
        hnil _ ((hmemI _).2 (by rw [map_sub, AlgHom.commutes]; simp))
      have hu : IsUnit (algebraMap k A (p a)) := (IsUnit.mk0 _ h).map (algebraMap k A)
      have := hr.isUnit_add_left_of_commute hu (Commute.all _ _)
      rwa [add_sub_cancel] at this
  haveI : Nontrivial A := nontrivial_of_ne (1 : A) 0 (fun h => by
    have := congrArg p h; simp at this)
  have hloc : IsLocalRing A := IsLocalRing.of_nonunits_add (fun a b ha hb => by
    rw [mem_nonunits_iff, hunit, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero])
  refine ⟨hloc, ?_⟩
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, not_not, hmemI]
