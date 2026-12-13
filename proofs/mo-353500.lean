-- Upstream: statements/mo-353500.lean (declaration OMA.S_mo_353500.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_353500
import Mathlib

open OMA.S_mo_353500

theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [src]
  · intro x y
    simp only [tgt, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, h1]
    group
  · intro g₁ g₂
    ext <;> simp [idMor]
  · intro g
    simp [src, tgt, idMor]
  · intro a b c
    ext <;> simp [vcomp, mul_assoc]
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [vcomp, idMor]
    · ext <;> simp [vcomp, idMor, src]
    · simp [src, tgt, vinv]
    · simp [src, tgt, vinv]
    · ext <;> simp [vcomp, idMor, src, vinv]
    · ext <;> simp [vcomp, idMor, tgt, vinv]
  · intro a₁ a₂ b₁ b₂ ha hb
    have ha' : a₂.right = τ a₁.left * a₁.right := ha
    ext
    · simp only [vcomp, SemidirectProduct.mul_left, SemidirectProduct.mul_right, ha', map_mul, MulAut.mul_apply, h2]
      group
    · simp [vcomp]
