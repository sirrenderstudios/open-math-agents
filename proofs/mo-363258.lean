-- Upstream: statements/mo-363258.lean (declaration OMA.S_mo_363258.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_363258
import Mathlib

namespace OMA.S_mo_363258

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d ι b j pair hd hι hb hj hbd hji d_e b_BM b_ord
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      refine ⟨by simp [d_e, hd], fun k => ?_⟩
      rcases k with _ | k <;> simp [d_e, map_sub, hd, hι] <;> abel
    · intro c
      refine ⟨by simp [b_BM, hb], fun k => ?_⟩
      rcases k with _ | k <;> simp [b_BM, map_sub, hb, hj] <;> abel
    · intro c k
      simp [b_ord, map_sub, hb, hj]
      abel
    · intro c x
      simp [hbd, hji, add_comm]
    · intro N c ω hc
      have key : ∀ n, ∑ k ∈ Finset.range (n + 1), pair (b_ord c k) (ω k) =
          ∑ k ∈ Finset.range (n + 1), pair (c k) (d_e ω k) - pair (c (n + 1)) (ι (ω n)) := by
        intro n
        induction n with
        | zero => simp [b_ord, d_e, hbd, hji]
        | succ n ih =>
          have hde : d_e ω (n + 1) = d (ω (n + 1)) - ι (ω n) := rfl
          have hbo : b_ord c (n + 1) = b (c (n + 1)) - j (c (n + 1 + 1)) := rfl
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => pair (c k) (d_e ω k)) (n + 1),
            hde, hbo]
          simp only [map_sub, AddMonoidHom.sub_apply, hbd, hji]
          abel
      rw [Fin.sum_univ_eq_sum_range (fun k => pair (b_ord c k) (ω k)),
        Fin.sum_univ_eq_sum_range (fun k => pair (c k) (d_e ω k))]
      rcases N with _ | n
      · simp
      · rw [key, hc]
        simp
  · intro R C _ _ _ r b j u hb hj hjj b_e x
    have hS : ∑ a : Fin r, ∑ c : Fin r, u a • u c • j a (j c x) = 0 := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
      · rintro ⟨a, c⟩ _
        simp only
        rw [smul_comm (u c) (u a), ← smul_add, ← smul_add, hjj, smul_zero, smul_zero]
      · rintro ⟨a, c⟩ _ hne heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [hj] at hne
    simp only [b_e, map_sub, map_sum, map_smul, hb, Finset.smul_sum, smul_sub,
      Finset.sum_sub_distrib, hS, smul_add, Finset.sum_add_distrib, zero_sub, sub_zero, neg_add]
    abel
  · intro bS jS b_eS N0 S0 e0 σ0
    have cyc : ∀ y : ℕ → (Fin 4 → ℤ), (∀ k, y k 2 = 0) → b_eS y = 0 := by
      intro y hy
      funext k i
      rcases k with _ | k <;> fin_cases i <;> simp [b_eS, bS, jS, hy]
    have c2 : ∀ z : ℕ → (Fin 4 → ℤ), b_eS z = 0 → ∀ k, z k 2 = 0 := by
      intro z h k
      have := congrFun (congrFun h (k + 1)) 3
      simpa [b_eS, bS, jS] using this
    have c1 : ∀ (w : ℕ → (Fin 4 → ℤ)) k, b_eS w k 1 = - w k 2 := by
      intro w k
      rcases k with _ | k <;> simp [b_eS, bS, jS]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; funext i; fin_cases i <;> simp [bS]
    · intro v; funext i; fin_cases i <;> simp [jS]
    · intro v i; fin_cases i <;> simp [bS, jS]
    · intro c
      apply cyc
      intro k
      rcases k with _ | k <;> simp [b_eS, bS, jS]
    · intro eConst
      refine ⟨?_, ?_, fun k => ?_⟩ <;> funext i <;> fin_cases i <;>
        simp [eConst, b_eS, bS, jS, N0, S0, e0, σ0]
    · intro z h k
      refine ⟨c2 z h k, ?_⟩
      funext i; fin_cases i <;> simp [bS, c2 z h k]
    · intro z h
      have hz := c2 z h
      obtain ⟨w, hw⟩ : ∃ w : ℕ → (Fin 4 → ℤ), w = fun k i => if i = 2 then z k 1 else 0 :=
        ⟨_, rfl⟩
      obtain ⟨z', hz'⟩ : ∃ z' : ℕ → (Fin 4 → ℤ), z' = fun k i => z k i + b_eS w k i := ⟨_, rfl⟩
      have z'1 : ∀ k, z' k 1 = 0 := by intro k; simp [hz', c1, hw]
      have z'2 : ∀ k, z' k 2 = 0 := by
        intro k; subst hz' hw; rcases k with _ | k <;> simp [b_eS, bS, jS, hz]
      refine ⟨z', w, cyc z' z'2, fun k => ⟨z'1 k, z'2 k⟩, fun k i => by rw [hz'], ?_⟩
      · subst hz'
        intro K hK k hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h1 := hK (m + 1) (by omega)
        have h2 := hK m (by omega)
        funext i
        subst hw
        fin_cases i <;> simp [b_eS, bS, jS, h1, h2]
    · intro z₁ z₂ w h₁ h₂ h
      have hw : ∀ k, w k 2 = 0 := by
        intro k
        have := h k 1
        rw [c1, (h₁ k).1, (h₂ k).1] at this
        omega
      have h0 := cyc w hw
      funext k i
      have := h k i
      rw [h0] at this
      simp only [Pi.zero_apply] at this
      omega

end OMA.S_mo_363258

theorem OMA.solution : type_of% @OMA.S_mo_363258.main := OMA.S_mo_363258.sb_main
