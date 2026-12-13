import OMAStatements.S_mo_263198
import Mathlib

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro h
  let A : NNReal → ENNReal := fun x => if x ≤ 1 then 1 else ⊤
  have hmono : Monotone A := by
    intro a b hab
    by_cases hb : b ≤ 1
    · have ha : a ≤ 1 := hab.trans hb
      simp [A, ha, hb]
    · simp [A, hb]
  have hleft : ∀ x : NNReal, Tendsto A (𝓝[<] x) (𝓝 (A x)) := by
    intro x
    refine Tendsto.congr' ?_ tendsto_const_nhds
    by_cases hx : x ≤ 1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy1 : y ≤ 1 := (le_of_lt hy).trans hx
      simp [A, hx, hy1]
    · have hx' : 1 < x := not_le.1 hx
      filter_upwards [Ioo_mem_nhdsLT hx'] with y hy
      have hy1 : ¬ y ≤ 1 := not_le.2 hy.1
      simp [A, hx, hy1]
  obtain ⟨m₀, hm0, h1, h2⟩ := h A hmono hleft ⟨1, one_pos, by simp [A]⟩
  have hlt : (1 : ENNReal) < m₀ := by
    by_contra hc
    have := h2 1 (by simpa using not_lt.1 hc)
    simp [A] at this
  obtain ⟨m, hm1, hm2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hm1' : ¬ m ≤ 1 := not_le.2 (by exact_mod_cast hm1)
  have := h1 m hm2
  simp [A, hm1'] at this
