-- Upstream: statements/mo-298846.lean (declaration OMA.S_mo_298846.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_298846
import Mathlib

open OMA.S_mo_298846

theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D z w hz
    refine ⟨?_, ?_⟩
    · unfold inCongruenceKernel snakeMap
      rw [D.comm, D.pCover_right_inv, hz]
    · unfold snakeMap
      rw [D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D z
    constructor
    · intro h
      exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx, rfl⟩
      unfold snakeMap
      rw [D.pCover_left_inv, hx]
  · intro D hsurj
    constructor
    · intro hcsp z hz
      have h1 : inCongruenceKernel D (snakeMap D z) := by
        unfold inCongruenceKernel snakeMap
        rw [D.comm, D.pCover_right_inv, hz]
      have h2 := hcsp _ h1
      exact ⟨D.pCoverInv.toFun z, h2, D.pCover_right_inv z⟩
    · intro h g hg
      obtain ⟨x, rfl⟩ := hsurj g
      have hz : D.piBar.toFun (D.pCover.toFun x) = D.barQuot.one := by
        rw [← D.comm]; exact hg
      obtain ⟨x', hx', hxx⟩ := h _ hz
      have : x' = x := by
        have := congrArg D.pCoverInv.toFun hxx
        rwa [D.pCover_left_inv, D.pCover_left_inv] at this
      rw [← this]; exact hx'
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro x hx
    unfold diagRoots at hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [h1] at h2
    exact absurd (congrArg Fin.val h2) (by simp)
