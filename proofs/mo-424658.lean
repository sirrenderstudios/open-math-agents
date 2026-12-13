import OMAStatements.S_mo_424658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424658.main := by
  intro G _
  have hker : (MulAut.conj (G := G)).ker = Subgroup.center G := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have := DFunLike.congr_fun h x
      simp only [MulAut.conj_apply, MulAut.one_apply] at this
      exact (mul_inv_eq_iff_eq_mul.1 this).symm
    · intro h
      ext x
      simp only [MulAut.conj_apply, MulAut.one_apply]
      rw [← h x, mul_inv_cancel_right]
  refine ⟨hker, ⟨QuotientGroup.lift _ MulAut.conj hker.ge, ?_, ?_⟩, ⟨?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro q
    refine QuotientGroup.induction_on q fun g h => ?_
    rw [QuotientGroup.lift_mk] at h
    exact (QuotientGroup.eq_one_iff g).2 (hker ▸ MonoidHom.mem_ker.2 h)
  · ext σ
    constructor
    · rintro ⟨q, rfl⟩
      refine QuotientGroup.induction_on q fun g => ?_
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g : G ⧸ Subgroup.center G), rfl⟩
  · rintro _ ⟨g, rfl⟩ σ
    refine ⟨σ g, ?_⟩
    ext x
    simp
