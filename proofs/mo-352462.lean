-- Upstream: statements/mo-352462.lean (declaration OMA.S_mo_352462.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_352462
import Mathlib

open OMA.S_mo_352462

theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ K H
    have hstab : ∀ x : X, IsClosed {g : G | g • x = x} := fun x =>
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    refine ⟨hstab, ?_, ?_, ?_⟩
    · intro hH
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
      obtain ⟨_, g, hg⟩ := hx
      apply hH
      have e : (H : Set G) = {a : G | (g * a * g⁻¹) • x = x} := by
        ext a; constructor
        · intro ha; exact (hg _).2 ⟨a, ha, rfl⟩
        · intro ha
          obtain ⟨h, hh, e⟩ := (hg _).1 ha
          have : a = h := by simpa using e
          rw [this]; exact hh
      rw [e]
      exact isClosed_eq (((continuous_const.mul continuous_id).mul continuous_const).smul
        continuous_const) continuous_const
    · have e : (fixedBySet K : Set X) = ⋂ k ∈ K, {x : X | k • x = x} := by
        ext x; simp [fixedBySet]
      rw [e]
      exact isClosed_biInter (fun k _ => isClosed_eq (continuous_const_smul k) continuous_id)
    · apply Set.Subset.antisymm
      · exact fun x hx k hk => hx k (subset_closure hk)
      · intro x hx k hk
        have hsub : K ⊆ {g : G | g • x = x} := fun k hk => hx k hk
        exact (closure_minimal hsub (hstab x)) hk
  · intro G X _ _ K H n hn
    have hfix : ∀ x : X, x ∈ fixedBySet K → n • x ∈ fixedBySet K := by
      intro x hx k hk
      have := hx _ ((hn k).1 hk)
      calc k • n • x = n • (n⁻¹ * k * n) • x := by simp [smul_smul, mul_assoc]
        _ = n • x := by rw [this]
    refine ⟨hfix, ?_, ?_⟩
    · rintro x ⟨hx, g, hg⟩
      refine ⟨hfix x hx, n * g, fun h hh => ?_⟩
      calc (n * g * h * (n * g)⁻¹) • n • x = n • (g * h * g⁻¹) • x := by
            simp [smul_smul, mul_assoc]
        _ = n • x := by rw [hg h hh]
    · rintro x ⟨hx, g, hg⟩
      refine ⟨hfix x hx, n * g, fun a => ?_⟩
      have key : a • n • x = n • x ↔ (n⁻¹ * a * n) • x = x := by
        constructor
        · intro h
          calc (n⁻¹ * a * n) • x = n⁻¹ • (a • n • x) := by simp [smul_smul, mul_assoc]
            _ = x := by rw [h]; simp
        · intro h
          calc a • n • x = n • (n⁻¹ * a * n) • x := by simp [smul_smul, mul_assoc]
            _ = n • x := by rw [h]
      rw [key, hg]
      constructor
      · rintro ⟨h, hh, e⟩
        refine ⟨h, hh, ?_⟩
        have : a = n * (n⁻¹ * a * n) * n⁻¹ := by group
        rw [this, e]; group
      · rintro ⟨h, hh, e⟩
        exact ⟨h, hh, by rw [e]; group⟩
  · intro G X Q _ _ _ _ _ _ _ _ _ K O hO hanti π hπc hπe H hH
    intro Y
    have hYmem : ∀ x, x ∈ Y ↔ ∃ H' ∈ O, (subconj H H' ∧ ¬ subconj H' H) ∧
        x ∈ upperStratum K H' := by
      intro x
      simp only [Y, Set.mem_iUnion, exists_prop]
    have hfixc : IsClosed (fixedBySet K : Set X) := by
      have e : (fixedBySet K : Set X) = ⋂ k ∈ K, {x : X | k • x = x} := by
        ext x; simp [fixedBySet]
      rw [e]
      exact isClosed_biInter (fun k _ => isClosed_eq (continuous_const_smul k) continuous_id)
    have hUclosed : ∀ H' : Subgroup G, IsClosed (upperStratum (X := X) K H') := by
      intro H'
      have hS : IsClosed {p : G × X | ∀ h ∈ H', (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
        have e : {p : G × X | ∀ h ∈ H', (p.1 * h * p.1⁻¹) • p.2 = p.2} =
            ⋂ h ∈ H', {p : G × X | (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
          ext p; simp
        rw [e]
        exact isClosed_biInter (fun h _ => isClosed_eq
          (((continuous_fst.mul continuous_const).mul continuous_fst.inv).smul continuous_snd)
          continuous_snd)
      have e : upperStratum (X := X) K H' = fixedBySet K ∩
          Prod.snd '' {p : G × X | ∀ h ∈ H', (p.1 * h * p.1⁻¹) • p.2 = p.2} := by
        ext x; constructor
        · rintro ⟨hx, g, hg⟩; exact ⟨hx, (g, x), hg, rfl⟩
        · rintro ⟨hx, ⟨g, y⟩, hg, rfl⟩; exact ⟨hx, g, hg⟩
      rw [e]
      exact hfixc.inter (isClosedMap_snd_of_compactSpace _ hS)
    have hYc : IsClosed Y :=
      isClosed_biUnion_finset (fun H' _ => isClosed_iUnion_of_finite (fun _ => hUclosed H'))
    have hexclosed : ∀ (H' : Subgroup G) (x : X), x ∈ exactStratum K H' →
        IsClosed (H' : Set G) := by
      rintro H' x ⟨_, g, hg⟩
      have e : (H' : Set G) = {a : G | (g * a * g⁻¹) • x = x} := by
        ext a; constructor
        · intro ha; exact (hg _).2 ⟨a, ha, rfl⟩
        · intro ha
          obtain ⟨h, hh, e⟩ := (hg _).1 ha
          have : a = h := by simpa using e
          rw [this]; exact hh
      rw [e]
      exact isClosed_eq (((continuous_const.mul continuous_id).mul continuous_const).smul
        continuous_const) continuous_const
    have hconj : ∀ (g g' a b : G), g' * a * g'⁻¹ = g * b * g⁻¹ →
        g⁻¹ * g' * a * (g⁻¹ * g')⁻¹ = b := by
      intro g g' a b e
      have : g⁻¹ * g' * a * (g⁻¹ * g')⁻¹ = g⁻¹ * (g' * a * g'⁻¹) * g := by group
      rw [this, e]; group
    have hexY : ∀ x, x ∈ exactStratum K H → x ∉ Y := by
      rintro x ⟨hx, g, hg⟩ hxY
      obtain ⟨H', _, ⟨_, hns⟩, _, g', hg'⟩ := (hYmem x).1 hxY
      apply hns
      refine ⟨g⁻¹ * g', fun h' hh' => ?_⟩
      obtain ⟨h, hh, e⟩ := (hg _).1 (hg' h' hh')
      rw [hconj g g' h' h e]; exact hh
    have hsub1 : ∀ x : X, x ∈ exactStratum K H → x ∈ upperStratum K H := by
      rintro x ⟨hx, g, hg⟩
      exact ⟨hx, g, fun h hh => (hg _).2 ⟨h, hh, rfl⟩⟩
    have hdiff : upperStratum K H \ Y = exactStratum K H := by
      ext x; constructor
      · rintro ⟨⟨hx, g, hg⟩, hxY⟩
        obtain ⟨H', hH'O, hxH'⟩ := hO x hx
        have hH'c := hexclosed H' x hxH'
        obtain ⟨_, g', hg'⟩ := hxH'
        have hupH' : x ∈ upperStratum K H' :=
          ⟨hx, g', fun h hh => (hg' _).2 ⟨h, hh, rfl⟩⟩
        have hs1 : subconj H H' := by
          refine ⟨g'⁻¹ * g, fun h hh => ?_⟩
          obtain ⟨h', hh', e⟩ := (hg' _).1 (hg h hh)
          rw [hconj g' g h h' e]; exact hh'
        have hs2 : subconj H' H := by
          by_contra hc
          exact hxY ((hYmem x).2 ⟨H', hH'O, ⟨hs1, hc⟩, hupH'⟩)
        obtain ⟨g0, hg0⟩ := hanti H H' hH hH'c hs1 hs2
        refine ⟨hx, g' * g0, fun a => ?_⟩
        rw [hg' a]; constructor
        · rintro ⟨h', hh', e⟩
          refine ⟨g0⁻¹ * h' * g0, ?_, ?_⟩
          · rw [hg0]
            have : g0 * (g0⁻¹ * h' * g0) * g0⁻¹ = h' := by group
            rw [this]; exact hh'
          · rw [e]; group
        · rintro ⟨h, hh, e⟩
          exact ⟨g0 * h * g0⁻¹, (hg0 h).1 hh, by rw [e]; group⟩
      · intro hx; exact ⟨hsub1 x hx, hexY x hx⟩
    refine ⟨hUclosed H, hYc, hdiff, hπc _ (hUclosed H), hπc _ hYc, ?_⟩
    ext q; constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hq⟩
      refine ⟨x, ?_, rfl⟩
      rw [← hdiff]
      exact ⟨hxU, fun hxY => hq ⟨x, hxY, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hsub1 x hx, rfl⟩, ?_⟩
      rintro ⟨y, hyY, hyx⟩
      obtain ⟨n, hn, hny⟩ := (hπe y x).1 hyx
      obtain ⟨H', hH'O, hbad, hy⟩ := (hYmem y).1 hyY
      apply hexY x hx
      rw [hYmem]
      refine ⟨H', hH'O, hbad, ?_⟩
      rw [← hny]
      obtain ⟨hyfix, g, hg⟩ := hy
      refine ⟨?_, n * g, fun h hh => ?_⟩
      · intro k hk
        have := hyfix _ ((hn k).1 hk)
        calc k • n • y = n • (n⁻¹ * k * n) • y := by simp [smul_smul, mul_assoc]
          _ = n • y := by rw [this]
      · calc (n * g * h * (n * g)⁻¹) • n • y = n • (g * h * g⁻¹) • y := by
              simp [smul_smul, mul_assoc]
          _ = n • y := by rw [hg h hh]
  · intro Q _ χc h0 hadd m
    induction m with
    | zero =>
      intro F _ hF0 _
      have : Fin.last 0 = (0 : Fin 1) := rfl
      rw [this, hF0, h0]; simp
    | succ m ih =>
      intro F hFc hF0 hmono
      rw [Fin.sum_univ_castSucc]
      have := ih (fun i => F i.castSucc) (fun i => hFc _) (by simpa using hF0)
        (fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.2 hab))
      rw [hadd (F (Fin.last (m+1))) (F (Fin.last m).castSucc) (hFc _) (hFc _)
        (hmono (Fin.le_last _)), this]
      simp only [Fin.succ_castSucc, Fin.succ_last]
      ring
