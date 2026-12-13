import OMAStatements.S_mo_325147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325147.main := by
  classical
  refine ⟨fun n c v hsum => ?_, fun n v => ?_⟩
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hle : ∑ x ∈ Finset.univ.erase v, c x ≤ ∑ x ∈ Finset.univ.erase v, 1 :=
      Finset.sum_le_sum fun u hu => by
        have := h2 u (Finset.ne_of_mem_erase hu); omega
    have hs := Finset.add_sum_erase Finset.univ c (Finset.mem_univ v)
    have hcard : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have hn : 0 < n := Fin.pos v
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
    omega
  · refine ⟨fun i => if i = v then 0 else 1, ?_, by simp, fun u => by dsimp only; split_ifs <;> omega⟩
    have hs := Finset.add_sum_erase Finset.univ (fun i : Fin n => if i = v then 0 else 1)
      (Finset.mem_univ v)
    have h2 : ∑ x ∈ Finset.univ.erase v, (if x = v then 0 else 1) = ∑ x ∈ Finset.univ.erase v, 1 :=
      Finset.sum_congr rfl fun u hu => by simp [Finset.ne_of_mem_erase hu]
    have hcard : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    simp only [if_true, zero_add] at hs
    rw [← hs, h2, Finset.sum_const, smul_eq_mul, mul_one, hcard]
