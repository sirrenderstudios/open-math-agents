import OMAStatements.S_mo_323762
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, instR, instN, x, d, A, instG, w, h, hx, hd, hw⟩
  have hdx : d * x ∈ A (w + 0) := SetLike.mul_mem_graded hd hx
  have hxd : x * d ∈ A (0 + w) := SetLike.mul_mem_graded hx hd
  rw [add_zero] at hdx
  rw [zero_add] at hxd
  have h1 : (1 : W) ∈ A w := by rw [← h]; exact sub_mem hdx hxd
  have h0 : (1 : W) ∈ A 0 := SetLike.one_mem_graded A
  have e1 := DirectSum.decompose_of_mem_same A h1
  have e2 := DirectSum.decompose_of_mem_ne A h0 (Ne.symm hw)
  exact one_ne_zero (e1.symm.trans e2)
