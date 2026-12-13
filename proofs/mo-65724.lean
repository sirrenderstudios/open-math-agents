import OMAStatements.S_mo_65724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65724.main := by
  classical
  intro G _ H h2
  have hn : H.Normal := Subgroup.normal_of_index_eq_two h2
  refine ⟨hn, ⟨MonoidHom.mk' (fun g => if g ∈ H then (1 : ℤˣ) else -1) ?_,
    fun g => ⟨fun hg => if_pos hg, fun hg => if_neg hg⟩⟩⟩
  intro a b
  have := Subgroup.mul_mem_iff_of_index_two h2 (a := a) (b := b)
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb, this]
