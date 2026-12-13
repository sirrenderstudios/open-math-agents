import OMAStatements.S_mo_461506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  intro R M _ _ _ e h
  have he : ∀ x : M, e (e x) = e x := fun x => LinearMap.congr_fun h x
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hk
    rw [LinearMap.mem_ker, he] at hk
    exact hk
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    exact ⟨e x, x - e x, ⟨x, rfl⟩, by rw [LinearMap.mem_ker, map_sub, he, sub_self], by abel⟩
  · ext x; simp [he]
  · ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩; simp [he]
    · intro hx; exact ⟨x, by simp [hx]⟩
  · ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      have h0 : x - e x = 0 := by simpa using hx
      exact (sub_eq_zero.1 h0).symm
    · rintro ⟨y, rfl⟩; simp [he]
  · intro x
    refine ⟨(⟨e x, ⟨x, rfl⟩⟩, ⟨x - e x, by rw [LinearMap.mem_ker, map_sub, he, sub_self]⟩),
      by simp, ?_⟩
    rintro ⟨⟨a, ⟨a', rfl⟩⟩, ⟨b, hb⟩⟩ hx
    have hb' : e b = 0 := LinearMap.mem_ker.1 hb
    have hx' : x = e a' + b := hx
    have h1 : e x = e a' := by rw [hx', map_add, he, hb', add_zero]
    have h2 : b = x - e x := by rw [h1, hx']; abel
    exact Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2)
