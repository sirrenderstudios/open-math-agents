-- Upstream: statements/mo-223844.lean (declaration OMA.S_mo_223844.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_223844
import Mathlib

open OMA.S_mo_223844

namespace OMA.S_mo_223844.Aux

theorem equiv_of {k K : Type} [Field k] [Field K] {p n : ℕ} [hp : Fact p.Prime] [CharP k p]
    {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (Θ : Theory k K p n V) : Nonempty (V false ≃ₗ[K] V true) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  let f : k × k → k × k := fun z => (z.1, z.2 ^ p - z.1 ^ n)
  let g : k × k → k × k := fun z => (z.1 ^ p, z.2 + z.1 ^ n)
  have af : admissible p n true false f := by
    refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
    intro z
    simp only [locus, f, if_true, Bool.false_eq_true, if_false]
    exact sub_eq_zero
  have ag : admissible p n false true g := by
    refine ⟨Poly.pow Poly.fst p, Poly.add Poly.snd (Poly.pow Poly.fst n), ?_⟩
    intro z
    simp only [locus, g, if_true, Bool.false_eq_true, if_false]
    rw [add_pow_char, ← pow_mul, ← pow_mul, mul_comm n p]
    constructor
    · intro h
      have : z.2 ^ p = 0 := by linear_combination h
      exact pow_eq_zero_iff hp0 |>.mp this
    · intro h; rw [h, zero_pow hp0, zero_add]
  have hfr : ∀ i, admissible p n i i (fr p : k × k → k × k) := by
    intro i
    refine ⟨Poly.pow Poly.fst p, Poly.pow Poly.snd p, ?_⟩
    intro z
    cases i
    · simp only [locus, fr, Bool.false_eq_true, if_false]
      exact pow_eq_zero_iff hp0
    · simp only [locus, fr, if_true]
      rw [← pow_mul z.1 p n, mul_comm p n, pow_mul z.1 n p]
      constructor
      · intro h
        exact (frobenius_inj k p) (by simpa [frobenius_def] using h)
      · intro h; rw [h]
  have hgf : g ∘ f = fr p := by
    funext z; simp [g, f, fr]
  have hfg : f ∘ g = fr p := by
    funext z
    simp only [Function.comp, f, g, fr, Prod.mk.injEq, true_and]
    rw [add_pow_char, ← pow_mul, ← pow_mul, mul_comm n p]; ring
  have bij : ∀ {i : Bool} {h : k × k → k × k} (c : admissible p n i i h), h = fr p →
      Function.Bijective (Θ.pull c) := by
    intro i h c e
    subst e
    exact Θ.frobenius c
  have c1 : admissible p n true true (g ∘ f) := by rw [hgf]; exact hfr true
  have c2 : admissible p n false false (f ∘ g) := by rw [hfg]; exact hfr false
  have b1 := bij c1 hgf
  have b2 := bij c2 hfg
  have hinj : Function.Injective (Θ.pull af) := by
    intro x y h
    apply b2.1
    rw [← Θ.comp ag af c2, ← Θ.comp ag af c2, h]
  have hsurj : Function.Surjective (Θ.pull af) := by
    intro y
    obtain ⟨x, hx⟩ := b1.2 y
    exact ⟨Θ.pull ag x, by rw [Θ.comp af ag c1, hx]⟩
  exact ⟨LinearEquiv.ofBijective (Θ.pull af) ⟨hinj, hsurj⟩⟩

end OMA.S_mo_223844.Aux

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n _ _ A B _ _ _ _ ΘA ΘB ⟨e⟩
  obtain ⟨eA⟩ := OMA.S_mo_223844.Aux.equiv_of ΘA
  obtain ⟨eB⟩ := OMA.S_mo_223844.Aux.equiv_of ΘB
  exact ⟨(eA.symm.trans e).trans eB⟩
