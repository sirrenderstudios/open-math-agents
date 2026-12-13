import OMAStatements.S_mo_479589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479589.main := by
  refine ⟨fun G X _ _ => ⟨fun hinj g x hgx => ?_, fun hfree => ?_⟩, fun G _ => ⟨fun hinj => ?_, fun hs => ?_⟩⟩
  · have := @hinj (g, x) (1, x) (by simp [hgx])
    exact (Prod.ext_iff.1 this).1
  · rintro ⟨g, x⟩ ⟨g', x'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 : (g'⁻¹ * g) • x = x := by rw [mul_smul, h1, inv_smul_smul]
    have h2 := hfree _ _ h3
    have h4 : g = g' := by rw [inv_mul_eq_one] at h2; exact h2.symm
    rw [h4]
  · exact ⟨fun a b => (Prod.ext_iff.1 (@hinj (a, PUnit.unit) (b, PUnit.unit) rfl)).1⟩
  · rintro ⟨g, x⟩ ⟨g', x'⟩ _
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
