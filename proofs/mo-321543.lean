import OMAStatements.S_mo_321543
import Mathlib

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_321543.main := by
  intro H
  have cofω : (ℵ_ ω).ord.cof = ℵ₀ := by
    rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
  refine ⟨?_, ?_⟩
  · have hL := (H ℵ₀ le_rfl).1 isSuccLimit_aleph0
    have K : (2 : Cardinal) ^ ℵ₀ ≠ ℵ_ ω := by
      intro h
      have := lt_cof_ord_power (le_refl ℵ₀) (one_lt_two : (1 : Cardinal) < 2)
      rw [h, cofω] at this
      exact lt_irrefl _ this
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨o, ho⟩ := mem_range_aleph_iff.2 (cantor ℵ₀).le
    rw [← ho] at hle hL K
    have hoω : o < ω := lt_of_le_of_ne (aleph_le_aleph.1 hle) (fun e => K (by rw [e]))
    obtain ⟨n, rfl⟩ := lt_omega0.1 hoω
    cases n with
    | zero =>
      have := cantor ℵ₀
      rw [← ho] at this
      simp at this
    | succ m =>
      rw [Nat.cast_succ, Ordinal.add_one_eq_succ, aleph_succ] at hL
      exact not_isSuccPrelimit_succ _ hL.isSuccPrelimit
  · have hs : IsStrongLimit (ℶ_ ω) := isStrongLimit_beth.2 isSuccLimit_omega0.isSuccPrelimit
    have hcof : (ℶ_ ω).ord.cof = ℵ₀ := by
      have := cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0
      simpa [cof_omega0] using this
    have hlt : ℵ₀ < ℶ_ ω := by
      rw [← beth_zero]; exact beth_strictMono omega0_pos
    refine ⟨ℶ_ ω, hs, ⟨aleph0_le_beth _, by rw [hcof]; exact hlt.ne⟩, ?_⟩
    have hL := (H _ (aleph0_le_beth _)).1 hs.isSuccLimit
    refine lt_of_le_of_ne (Order.succ_le_of_lt (cantor _)) (fun e => ?_)
    rw [← e] at hL
    exact not_isSuccPrelimit_succ _ hL.isSuccPrelimit
