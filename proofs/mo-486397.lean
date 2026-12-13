import OMAStatements.S_mo_486397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486397.main := by
  intro G _ n
  refine ⟨inferInstance, Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ n), rfl, ?_⟩
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  rw [← Subgroup.map_top_of_surjective (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries n))
    (QuotientGroup.mk'_surjective _), ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  exact (QuotientGroup.eq_one_iff x).2 hx
