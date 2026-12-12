-- Upstream: statements/mo-196166.lean (declaration OMA.S_mo_196166.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_196166
import Mathlib

open OMA.S_mo_196166

theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcov
  constructor
  · intro h i j
    exact h.preimage continuous_subtype_val
  · intro h
    let V : ι × ι → TopologicalSpace.Opens (X × X) := fun p => ⟨U p.1 ×ˢ U p.2, (hU p.1).prod (hU p.2)⟩
    have hV : iSup V = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, y⟩ -
      have hx : x ∈ ⋃ i, U i := hcov ▸ Set.mem_univ x
      have hy : y ∈ ⋃ i, U i := hcov ▸ Set.mem_univ y
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, j), ⟨hi, hj⟩⟩
    exact (TopologicalSpace.IsOpenCover.isClosed_iff_coe_preimage (TopologicalSpace.IsOpenCover.mk hV)).2 fun p => h p.1 p.2
