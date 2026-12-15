import OMAStatements.S_mo_365429
import Mathlib

open OMA.S_mo_365429

theorem OMA.solution : type_of% @OMA.S_mo_365429.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I E _ i p hi hp hex
    choose e he using fun j : I => hp (Finsupp.single j 1)
    refine ⟨Finsupp.liftAddHom (fun j => zmultiplesHom E (e j)), ?_⟩
    apply Finsupp.addHom_ext
    intro j m
    simp [he]
  · intro A _ hW n hn f
    haveI : NeZero n := ⟨by omega⟩
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    let S : AddSubgroup (A × ℤ) :=
      (f.comp (AddMonoidHom.fst A ℤ) - (Int.castAddHom (ZMod n)).comp (AddMonoidHom.snd A ℤ)).ker
    have memS : ∀ x : A × ℤ, x ∈ S ↔ f x.1 = (x.2 : ZMod n) := by
      intro x; simp [S, sub_eq_zero]
    let i : ℤ →+ S :=
      { toFun := fun k => ⟨(0, (n : ℤ) * k), (memS _).2 (by simp)⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := by intro a b; apply Subtype.ext; simp [mul_add] }
    let p : S →+ A := (AddMonoidHom.fst A ℤ).comp S.subtype
    have inj : Function.Injective i := by
      intro k k' h
      have := congrArg (fun x : S => (x : A × ℤ).2) h
      exact mul_left_cancel₀ hn' this
    have surj : Function.Surjective p := by
      intro a
      exact ⟨⟨(a, ((f a).val : ℤ)), (memS _).2 (by simp)⟩, rfl⟩
    have ex : i.range = p.ker := by
      ext ⟨⟨a, m⟩, hm⟩
      simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      constructor
      · rintro ⟨k, hk⟩
        rw [← hk]
        rfl
      · intro h0
        have ha : a = 0 := h0
        subst ha
        have hm' : ((m : ZMod n)) = 0 := by rw [← (memS _).1 hm]; simp
        obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).1 hm'
        exact ⟨k, Subtype.ext rfl⟩
    obtain ⟨s, hs⟩ := hW S i p inj surj ex
    refine ⟨(AddMonoidHom.snd A ℤ).comp (S.subtype.comp s), fun a => ?_⟩
    have h1 := (memS _).1 (s a).2
    have h2 : ((s a : A × ℤ)).1 = a := DFunLike.congr_fun hs a
    show (((s a : A × ℤ)).2 : ZMod n) = f a
    rw [← h1, h2]
  · intro n hn
    haveI : NeZero n := ⟨by omega⟩
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · intro hW
      have inj : Function.Injective (AddMonoidHom.mulLeft (n : ℤ)) :=
        fun a b h => mul_left_cancel₀ hn' h
      have surj : Function.Surjective (Int.castAddHom (ZMod n)) := ZMod.intCast_surjective
      have ex : (AddMonoidHom.mulLeft (n : ℤ)).range = (Int.castAddHom (ZMod n)).ker := by
        ext m
        simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft,
          eq_intCast]
        constructor
        · rintro ⟨k, rfl⟩
          simp
        · intro h
          obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m n).1 h
          exact ⟨k, hk.symm⟩
      obtain ⟨s, hs⟩ := hW ℤ _ _ inj surj ex
      have h1 : s 1 = 0 := by
        have h := map_zsmul s (n : ℤ) 1
        rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, map_zero,
          smul_eq_mul] at h
        rcases mul_eq_zero.1 h.symm with h' | h'
        · exact absurd h' hn'
        · exact h'
      have h2 := DFunLike.congr_fun hs 1
      simp only [AddMonoidHom.comp_apply, h1, map_zero, AddMonoidHom.id_apply] at h2
      have h3 : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one]; exact h2.symm
      exact Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 n).1 h3)
    · rintro rfl
      intro E _ i p hi hp hex
      refine ⟨0, ?_⟩
      apply AddMonoidHom.ext
      intro x
      exact Subsingleton.elim _ _
