-- Upstream: statements/mo-380417.lean (declaration OMA.S_mo_380417.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_380417
import Mathlib

open OMA.S_mo_380417

theorem OMA.solution : type_of% @OMA.S_mo_380417.main := by
  intro G _ H hab C N
  have hHC : H ≤ C := fun a ha => Subgroup.mem_centralizer_iff.2 fun b hb => hab b hb a ha
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have nC : (H.subgroupOf C).Normal := (Subgroup.normal_subgroupOf_iff hHC).2 fun h k hh hk => by
    have e := Subgroup.mem_centralizer_iff.1 hk h hh
    rw [← e]
    simpa using hh
  have nN : (H.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff (hHC.trans hCN)).2 fun h k hh hk =>
      (Subgroup.mem_normalizer_iff.1 hk h).1 hh
  have hle : H.subgroupOf C ≤ (H.subgroupOf N).comap (Subgroup.inclusion hCN) := fun x hx => by
    simpa [Subgroup.mem_subgroupOf] using hx
  refine ⟨hHC, hCN, nC, nN, nC, nN, QuotientGroup.map _ _ (Subgroup.inclusion hCN) hle, ?_⟩
  intro x y hxy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq] at hxy
  rw [QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using hxy
