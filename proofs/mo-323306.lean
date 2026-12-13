import OMAStatements.S_mo_323306
import Mathlib

open OMA.S_mo_323306

theorem OMA.solution : type_of% @OMA.S_mo_323306.main := by
  intro X _ w
  have hdef : ∀ y x : X, horofunction w y x = dist x y - dist w y := fun _ _ => rfl
  have hb : ∀ y z x : X, |horofunction w y x - horofunction w z x| ≤ 2 * dist y z := by
    intro y z x
    rw [hdef, hdef, abs_le]
    have h1 := abs_le.1 (abs_dist_sub_le y z x)
    have h2 := abs_le.1 (abs_dist_sub_le y z w)
    rw [dist_comm x y, dist_comm x z, dist_comm w y, dist_comm w z]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨fun y => ⟨by rw [hdef]; ring, LipschitzWith.of_dist_le_mul fun a b => ?_⟩,
    fun y z => ⟨?_, ?_⟩, fun y z h => ?_⟩
  · rw [Real.dist_eq, hdef, hdef, NNReal.coe_one, one_mul]
    have e : dist a y - dist w y - (dist b y - dist w y) = dist a y - dist b y := by ring
    rw [e]
    exact abs_dist_sub_le a b y
  · have hbdd : BddAbove (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
      ⟨2 * dist y z, by rintro _ ⟨x, rfl⟩; exact hb y z x⟩
    have ey : |horofunction w y y - horofunction w z y| = |dist y z + (dist w y - dist w z)| := by
      rw [hdef, hdef, dist_self, ← abs_neg]; congr 1; ring
    have ez : |horofunction w y z - horofunction w z z| = |dist y z - (dist w y - dist w z)| := by
      rw [hdef, hdef, dist_self, dist_comm z y]; congr 1; ring
    have hy : |horofunction w y y - horofunction w z y| ≤
        sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
      le_csSup hbdd ⟨y, rfl⟩
    have hz : |horofunction w y z - horofunction w z z| ≤
        sSup (Set.range fun x : X => |horofunction w y x - horofunction w z x|) :=
      le_csSup hbdd ⟨z, rfl⟩
    rw [ey] at hy
    rw [ez] at hz
    rcases le_total 0 (dist w y - dist w z) with hc | hc
    · exact le_trans (le_trans (by linarith) (le_abs_self _)) hy
    · exact le_trans (le_trans (by linarith) (le_abs_self _)) hz
  · haveI : Nonempty X := ⟨w⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hb y z x)
  · have h1 := congrFun h y
    have h2 := congrFun h z
    rw [hdef, hdef, dist_self] at h1 h2
    rw [dist_comm z y] at h2
    have h3 : dist y z = 0 := by linarith
    exact dist_eq_zero.1 h3
