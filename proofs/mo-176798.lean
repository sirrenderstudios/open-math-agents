-- Upstream: statements/mo-176798.lean (declaration OMA.S_mo_176798.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_176798
import Mathlib

namespace OMA.S_mo_176798

theorem sb_dec (s : Finset ℕ) :
    (∑ i ∈ s, (-2:ℤ) ^ i) = (if 0 ∈ s then 1 else 0) +
      (-2) * ∑ i ∈ s.preimage (· + 1) (add_left_injective 1).injOn, (-2:ℤ) ^ i := by
  classical
  have h1 : (∑ i ∈ s.preimage (· + 1) (add_left_injective 1).injOn, (-2:ℤ) ^ (i + 1)) =
      ∑ i ∈ (s.preimage (· + 1) (add_left_injective 1).injOn).image (· + 1), (-2:ℤ) ^ i :=
    (Finset.sum_image (fun a _ b _ h => add_left_injective 1 h)).symm
  rw [Finset.image_preimage] at h1
  simp only [pow_succ', ← Finset.mul_sum] at h1
  rw [h1, ← Finset.sum_filter_add_sum_filter_not s (fun x => x ∈ Set.range (· + 1)), add_comm]
  congr 1
  rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl (g := fun i => if i = 0 then (1:ℤ) else 0)]
  · rw [Finset.sum_ite_eq']
  · intro i _
    rcases i with _ | i
    · simp
    · simp

theorem sb_surj : ∀ n : ℕ, ∀ z : ℤ, (3 * z - 1).natAbs < n → ∃ s : Finset ℕ, ∑ i ∈ s, (-2:ℤ) ^ i = z := by
  intro n
  induction n with
  | zero => intro z h; omega
  | succ n ih =>
    intro z hz
    by_cases h0 : z = 0
    · exact ⟨∅, by simp [h0]⟩
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
    · obtain ⟨t, ht⟩ := ih (-k) (by omega)
      refine ⟨t.image (· + 1), ?_⟩
      have hp : (t.image (· + 1)).preimage (· + 1) (add_left_injective 1).injOn = t := by
        ext m; simp
      rw [sb_dec, hp, ht]
      simp
      omega
    · obtain ⟨t, ht⟩ := ih (-k) (by omega)
      refine ⟨insert 0 (t.image (· + 1)), ?_⟩
      have hp : (insert 0 (t.image (· + 1))).preimage (· + 1) (add_left_injective 1).injOn = t := by
        ext m; simp
      rw [sb_dec, hp, ht]
      simp
      omega

theorem sb_injN : ∀ N : ℕ, ∀ s t : Finset ℕ, (∀ i ∈ s, i < N) → (∀ i ∈ t, i < N) →
    ∑ i ∈ s, (-2:ℤ) ^ i = ∑ i ∈ t, (-2:ℤ) ^ i → s = t := by
  intro N
  induction N with
  | zero =>
    intro s t hs ht _
    ext i
    constructor
    · intro hi; exact absurd (hs i hi) (by omega)
    · intro hi; exact absurd (ht i hi) (by omega)
  | succ N ih =>
    intro s t hs ht hst
    rw [sb_dec s, sb_dec t] at hst
    have hXY : (∑ i ∈ s.preimage (· + 1) (add_left_injective 1).injOn, (-2:ℤ) ^ i) =
        (∑ i ∈ t.preimage (· + 1) (add_left_injective 1).injOn, (-2:ℤ) ^ i) ∧ (0 ∈ s ↔ 0 ∈ t) := by
      split_ifs at hst with a b b
      · exact ⟨by omega, by tauto⟩
      · omega
      · omega
      · exact ⟨by omega, by tauto⟩
    have hP := ih _ _ (fun i hi => by have := hs _ (Finset.mem_preimage.1 hi); omega)
      (fun i hi => by have := ht _ (Finset.mem_preimage.1 hi); omega) hXY.1
    ext m
    rcases m with _ | m
    · exact hXY.2
    · have := congrArg (m ∈ ·) hP
      simpa [Finset.mem_preimage] using this

theorem sb_main :
    IsSGenerator (-2 : ℤ) ∧
    (1 : ℤ) + 1 = (-2) + (-2) ^ 2 ∧
    ∀ (R : Type*) [Ring R] (x : R), IsSGenerator x → 1 + 1 = x + x ^ 2 →
      ∃ e : ℤ ≃+* R, e (-2) = x := by
  unfold IsSGenerator
  have hsurj : ∀ z : ℤ, ∃ s : Finset ℕ, ∑ i ∈ s, (-2:ℤ) ^ i = z :=
    fun z => sb_surj _ z (Nat.lt_succ_self _)
  have hinj : ∀ s t : Finset ℕ, ∑ i ∈ s, (-2:ℤ) ^ i = ∑ i ∈ t, (-2:ℤ) ^ i → s = t := by
    intro s t h
    refine sb_injN (s.sup id + t.sup id + 1) s t (fun i hi => ?_) (fun i hi => ?_) h
    · have := Finset.le_sup (f := id) hi; simp only [id] at this; omega
    · have := Finset.le_sup (f := id) hi; simp only [id] at this; omega
  refine ⟨⟨fun s t h => hinj s t h, hsurj⟩, by norm_num, ?_⟩
  intro R _ x hx hrel
  have hy : x + 2 = 0 := by
    obtain ⟨s, hs⟩ := hx.2 (x + 2)
    have hxy : x * (x + 2) = x + 2 := by
      calc x * (x + 2) = (x + x ^ 2) + x := by noncomm_ring
        _ = (1 + 1) + x := by rw [hrel]
        _ = x + 2 := by rw [one_add_one_eq_two, add_comm]
    have hm : ∑ i ∈ s.map ⟨(· + 1), add_left_injective 1⟩, x ^ i = ∑ i ∈ s, x ^ i := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_succ']
      rw [← Finset.mul_sum]
      simp only at hs
      rw [hs, hxy]
    have hss := hx.1 hm
    have he : s = ∅ := by
      by_contra hne
      obtain ⟨m, hm', hmax⟩ := s.exists_max_image id (Finset.nonempty_iff_ne_empty.2 hne)
      have h2 : m + 1 ∈ s := by
        rw [← hss]; exact Finset.mem_map_of_mem _ hm'
      have := hmax _ h2
      simp at this
    simp only at hs
    rw [← hs, he, Finset.sum_empty]
  have hx2 : x = -2 := eq_neg_of_add_eq_zero_left hy
  have hcast : ∀ s : Finset ℕ, ((∑ i ∈ s, (-2:ℤ) ^ i : ℤ) : R) = ∑ i ∈ s, x ^ i := by
    intro s; push_cast; rw [hx2]
  refine ⟨RingEquiv.ofBijective (Int.castRingHom R) ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    obtain ⟨s, rfl⟩ := hsurj a
    obtain ⟨t, rfl⟩ := hsurj b
    have h3 : (fun s : Finset ℕ => ∑ i ∈ s, x ^ i) s = (fun s : Finset ℕ => ∑ i ∈ s, x ^ i) t := by
      simp only
      rw [← hcast, ← hcast]
      exact hab
    rw [hx.1 h3]
  · intro r
    obtain ⟨s, hs⟩ := hx.2 r
    exact ⟨_, (hcast s).trans hs⟩
  · simp [hx2]

end OMA.S_mo_176798

theorem OMA.solution : type_of% @OMA.S_mo_176798.main := OMA.S_mo_176798.sb_main
