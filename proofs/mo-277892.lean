-- Upstream: statements/mo-277892.lean (declaration OMA.S_mo_277892.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_277892
import Mathlib

open OMA.S_mo_277892

namespace OMA.Aux277892

open Classical in
noncomputable def sub (c : Prop) : AddSubgroup (ZMod 2) := if c then ⊤ else ⊥

lemma mem_sub {c : Prop} (h : c) (x : ZMod 2) : x ∈ sub c := by
  classical
  simp [sub, h]

lemma eq_zero_of_not {c : Prop} (h : ¬ c) (x : sub c) : x = 0 := by
  classical
  obtain ⟨v, hv⟩ := x
  simp only [sub, h, if_false, AddSubgroup.mem_bot] at hv
  subst hv; rfl

open Classical in
noncomputable def incl (c d : Prop) : sub c →+ sub d where
  toFun x := ⟨if d then x.1 else 0, by
    by_cases hd : d
    · exact mem_sub hd _
    · simp only [hd, if_false]; exact zero_mem _⟩
  map_zero' := by ext; simp
  map_add' x y := by
    ext
    by_cases hd : d <;> simp [hd]

lemma incl_val (c d : Prop) (hd : d) (x : sub c) : ((incl c d x : sub d) : ZMod 2) = x.1 := by
  classical
  simp [incl, hd]

lemma incl_zero (c d : Prop) (hd : ¬ d) (x : sub c) : incl c d x = 0 :=
  eq_zero_of_not hd _

noncomputable def ex (m : ℤ) : HyperplaneCohomSeq where
  HX i k := sub (i = 1 ∧ k ≤ m - 2)
  HXH i k := sub (i = 0 ∧ k = m - 1)
  addX i k := inferInstance
  addXH i k := inferInstance
  mulH i k := incl _ _
  res i k := incl _ _
  conn i k := incl _ _
  exact_X i k x := by
    change incl _ _ x = 0 ↔ ∃ y, incl _ _ y = x
    by_cases hc : i = 1 ∧ k ≤ m - 2
    · have h1 : ¬ (i = 0 ∧ k = m - 1) := by omega
      have h2 : i = 1 ∧ k - 1 ≤ m - 2 := by omega
      refine ⟨fun _ => ⟨⟨x.1, mem_sub h2 _⟩, ?_⟩, fun _ => incl_zero _ _ h1 _⟩
      ext; rw [incl_val _ _ hc]
    · rw [eq_zero_of_not hc x]
      exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  exact_XH i k y := by
    change incl _ _ y = 0 ↔ ∃ x, incl _ _ x = y
    by_cases hc : i = 0 ∧ k = m - 1
    · have h1 : i + 1 = 1 ∧ k - 1 ≤ m - 2 := by omega
      have h2 : ¬ (i = 1 ∧ k ≤ m - 2) := by omega
      constructor
      · intro h
        refine ⟨0, ?_⟩
        rw [map_zero]
        ext
        have := congrArg Subtype.val h
        rw [incl_val _ _ h1] at this
        rw [this]; rfl
      · rintro ⟨x, rfl⟩
        rw [eq_zero_of_not h2 x, map_zero, map_zero]
    · rw [eq_zero_of_not hc y]
      exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  exact_conn i k z := by
    change incl _ _ z = 0 ↔ ∃ y, incl _ _ y = z
    by_cases hc : i + 1 = 1 ∧ k - 1 ≤ m - 2
    · by_cases hk : k ≤ m - 2
      · have h1 : i + 1 = 1 ∧ k ≤ m - 2 := ⟨hc.1, hk⟩
        have h2 : ¬ (i = 0 ∧ k = m - 1) := by omega
        constructor
        · intro h
          refine ⟨0, ?_⟩
          rw [map_zero]
          ext
          have := congrArg Subtype.val h
          rw [incl_val _ _ h1] at this
          rw [this]; rfl
        · rintro ⟨y, rfl⟩
          rw [eq_zero_of_not h2 y, map_zero, map_zero]
      · have h1 : ¬ (i + 1 = 1 ∧ k ≤ m - 2) := by omega
        have h2 : i = 0 ∧ k = m - 1 := by omega
        refine ⟨fun _ => ⟨⟨z.1, mem_sub h2 _⟩, ?_⟩, fun _ => incl_zero _ _ h1 _⟩
        ext; rw [incl_val _ _ hc]
    · rw [eq_zero_of_not hc z]
      exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩

end OMA.Aux277892

open OMA.Aux277892 in
theorem OMA.solution : type_of% @OMA.S_mo_277892.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S m h i hi x
    let _ : ∀ i k, AddCommGroup (S.HX i k) := S.addX
    let _ : ∀ i k, AddCommGroup (S.HXH i k) := S.addXH
    have hgen : ∀ k', k' = m - ↑(i + 1) → ∀ z : S.HX (i + 1) k', z = (S.addX (i + 1) k').zero := by
      intro k' e
      subst e
      exact h (i + 1) (by omega)
    have hc := hgen _ (by push_cast; ring) (S.conn i (m - ↑i) x)
    obtain ⟨x', hx'⟩ := (S.exact_XH i (m - ↑i) x).mp hc
    rw [← hx', h i hi x']
    exact map_zero (S.res i (m - ↑i))
  · intro S m
    let _ : ∀ i k, AddCommGroup (S.HX i k) := S.addX
    let _ : ∀ i k, AddCommGroup (S.HXH i k) := S.addXH
    constructor
    · intro h i hi
      constructor
      · intro x
        exact (S.exact_X i (m - 1 - i) x).mp (h i hi _)
      · intro a b hab
        have h0 : S.mulH (i + 1) (m - 1 - i) (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        obtain ⟨y, hy⟩ := (S.exact_conn i (m - 1 - i) (a - b)).mp h0
        rw [h i hi y] at hy
        have : a - b = 0 := by rw [← hy]; exact map_zero (S.conn i (m - 1 - i))
        exact sub_eq_zero.mp this
    · intro h i hi y
      obtain ⟨hs, hinj⟩ := h i hi
      have h1 : S.mulH (i + 1) (m - 1 - i) (S.conn i (m - 1 - i) y) = 0 :=
        (S.exact_conn i (m - 1 - i) _).mpr ⟨y, rfl⟩
      have h2 : S.conn i (m - 1 - i) y = 0 := by
        apply hinj
        rw [h1, map_zero]
      obtain ⟨x, rfl⟩ := (S.exact_XH i (m - 1 - i) y).mp h2
      obtain ⟨w, rfl⟩ := hs x
      exact (S.exact_X i (m - 1 - i) _).mpr ⟨w, rfl⟩
  · intro m
    refine ⟨ex m, ?_, ?_, ?_⟩
    · intro i hi x
      exact eq_zero_of_not (by omega) x
    · intro h
      have hc : (1 = 1 ∧ (m - 1 - ((1 : ℕ) : ℤ)) ≤ m - 2) := by omega
      have := h 1 le_rfl ⟨1, mem_sub hc _⟩
      have := congrArg Subtype.val this
      change (1 : ZMod 2) = 0 at this
      exact absurd this (by decide)
    · intro i hi x
      exact eq_zero_of_not (by omega) x
