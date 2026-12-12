-- Upstream: statements/mo-353500.lean (declaration OMA.S_mo_353500.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_353500
import Mathlib

open OMA.S_mo_353500

theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α hτ hP
  refine ⟨fun x y => by simp [src], fun x y => ?_, fun g₁ g₂ => ?_,
    fun g => ⟨rfl, by simp [tgt, idMor]⟩, fun a b c => ?_, fun a => ?_, ?_⟩
  · simp only [tgt, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, hτ]
    group
  · ext <;> simp [idMor]
  · ext <;> simp [vcomp, mul_assoc]
  · refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩ <;> (try ext) <;> simp [vcomp, idMor, vinv, tgt, src]
  · intro a₁ a₂ b₁ b₂ ha hb
    ext
    · simp only [vcomp, SemidirectProduct.mul_left, src, tgt] at ha hb ⊢
      rw [ha, map_mul, MulAut.mul_apply, hP]
      simp [mul_assoc]
    · simp [vcomp]
