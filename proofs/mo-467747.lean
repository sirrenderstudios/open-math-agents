-- Upstream: statements/mo-467747.lean (declaration OMA.S_mo_467747.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_467747
import Mathlib

open OMA.S_mo_467747 Filter

theorem OMA.solution : type_of% @OMA.S_mo_467747.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U F₀ hpt
    obtain ⟨_, _, _, hcov⟩ := hpt
    by_cases hbot : F₀ = ⊥
    · subst hbot
      have hc : IsBlassCover (m := 0) (I := fun _ => PUnit) (F := fun _ => ⊥)
          (⊥ : Filter PUnit) (fun k => k.elim0) := by
        unfold IsBlassCover; exact bot_le
      obtain ⟨k, _⟩ := @hcov PUnit ⊥ 0 (fun _ => PUnit) (fun _ => ⊥) (fun k => k.elim0) hc
        (Quotient.mk _ ⟨fun _ => PUnit.unit, Filter.tendsto_bot⟩)
      exact k.elim0
    · obtain ⟨Fd, hFd⟩ : ∃ Fd : Filter (ℕ × U), ∀ S, S ∈ Fd ↔
          ∃ g : U → ℕ, ∃ A ∈ F₀, ∀ n u, u ∈ A → g u ≤ n → (n, u) ∈ S :=
        ⟨{ sets := {S | ∃ g : U → ℕ, ∃ A ∈ F₀, ∀ n u, u ∈ A → g u ≤ n → (n, u) ∈ S}
           univ_sets := ⟨fun _ => 0, Set.univ, Filter.univ_mem, fun _ _ _ _ => trivial⟩
           sets_of_superset := fun ⟨g, A, hA, h⟩ hST =>
             ⟨g, A, hA, fun n u hu hn => hST (h n u hu hn)⟩
           inter_sets := fun ⟨g, A, hA, h⟩ ⟨g', A', hA', h'⟩ =>
             ⟨fun u => max (g u) (g' u), A ∩ A', Filter.inter_mem hA hA',
               fun n u hu hn => ⟨h n u hu.1 (le_trans (le_max_left _ _) hn),
                 h' n u hu.2 (le_trans (le_max_right _ _) hn)⟩⟩ },
         fun S => Iff.rfl⟩
      have hsnd : Tendsto (Prod.snd : ℕ × U → U) Fd F₀ :=
        Filter.tendsto_def.2 (fun B hB => (hFd _).2 ⟨fun _ => 0, B, hB, fun n u hu _ => hu⟩)
      have hc : IsBlassCover (I := fun _ : Fin 1 => ℕ × U) (F := fun _ => Fd) F₀
          (fun _ => Quotient.mk _ ⟨Prod.snd, hsnd⟩) := by
        show F₀ ≤ ⨆ _ : Fin 1, Filter.map Prod.snd Fd
        rw [iSup_const]
        apply Filter.le_def.2
        intro B hB
        obtain ⟨g, A, hA, h⟩ := (hFd _).1 (Filter.mem_map.1 hB)
        exact Filter.mem_of_superset hA (fun u hu => h (g u) u hu le_rfl)
      obtain ⟨k, x, hx⟩ := @hcov U F₀ 1 (fun _ => ℕ × U) (fun _ => Fd)
        (fun _ => Quotient.mk _ ⟨Prod.snd, hsnd⟩) hc (blassId F₀)
      obtain ⟨⟨h, hh⟩, rfl⟩ := Quotient.exists_rep x
      have hx' : (Quotient.mk (BlassSetoid F₀ F₀) ⟨Prod.snd ∘ h, hsnd.comp hh⟩ :
          BlassHom F₀ F₀) = Quotient.mk _ ⟨id, Filter.tendsto_id⟩ := hx
      have heq : (Prod.snd ∘ h) =ᶠ[F₀] id := Quotient.exact hx'
      have hS : {p : ℕ × U | (h p.2).1 + 1 ≤ p.1} ∈ Fd :=
        (hFd _).2 ⟨fun u => (h u).1 + 1, Set.univ, Filter.univ_mem, fun n u _ hn => hn⟩
      have h1 := Filter.tendsto_def.1 hh _ hS
      have h2 : (∅ : Set U) ∈ F₀ := by
        filter_upwards [h1, heq] with u hu1 hu2
        have e : (h u).2 = u := hu2
        have : (h (h u).2).1 + 1 ≤ (h u).1 := hu1
        rw [e] at this
        omega
      exact hbot (Filter.empty_mem_iff_bot.1 h2)
  · intro U F₀
    constructor
    · rintro ⟨hemp, hdich⟩
      have hne : F₀ ≠ ⊥ := by
        intro h
        subst h
        exact hemp.false (Quotient.mk _ ⟨fun _ => PUnit.unit, Filter.tendsto_bot⟩)
      have hfac : ∀ B : Set U,
          (∃ h₁ : BlassHom F₀ (F₀.comap (Subtype.val : B → U)),
            blassComp (blassIncl F₀ B) h₁ = blassId F₀) → B ∈ F₀ := by
        rintro B ⟨h₁, hh⟩
        obtain ⟨⟨k, hk⟩, rfl⟩ := Quotient.exists_rep h₁
        have hx' : (Quotient.mk (BlassSetoid F₀ F₀)
            ⟨Subtype.val ∘ k, Filter.tendsto_comap.comp hk⟩ : BlassHom F₀ F₀) =
            Quotient.mk _ ⟨id, Filter.tendsto_id⟩ := hh
        have heq : (Subtype.val ∘ k) =ᶠ[F₀] id := Quotient.exact hx'
        filter_upwards [heq] with u hu
        have e : ((k u : B) : U) = u := hu
        rw [← e]; exact (k u).2
      have hmem : ∀ A : Set U, A ∈ F₀ ∨ Aᶜ ∈ F₀ := by
        intro A
        rcases hdich U F₀ A (blassId F₀) with h | h
        · exact Or.inl (hfac A h)
        · exact Or.inr (hfac Aᶜ h)
      exact ⟨Ultrafilter.ofComplNotMemIff F₀ (fun s =>
        ⟨fun h => (hmem s).resolve_right h, fun hs hsc => hne (Filter.empty_mem_iff_bot.1 (by
          have := Filter.inter_mem hs hsc
          rwa [Set.inter_compl_self] at this))⟩), rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨⟨fun h => ?_⟩, ?_⟩
      · obtain ⟨⟨f, hf⟩, -⟩ := Quotient.exists_rep h
        have h0 : Filter.map f (u : Filter U) = ⊥ := le_bot_iff.1 hf
        exact u.neBot.ne (Filter.map_eq_bot_iff.1 h0)
      · intro I F A h
        obtain ⟨⟨f, hf⟩, rfl⟩ := Quotient.exists_rep h
        have key : ∀ B : Set I, f ⁻¹' B ∈ (u : Filter U) →
            ∃ h₁ : BlassHom (u : Filter U) (F.comap (Subtype.val : B → I)),
              blassComp (blassIncl F B) h₁ = Quotient.mk (BlassSetoid _ _) ⟨f, hf⟩ := by
          intro B hB
          classical
          obtain ⟨u0, hu0⟩ := u.neBot.nonempty_of_mem hB
          obtain ⟨k, hk0⟩ : ∃ k : U → B, ∀ x, f x ∈ B → (k x : I) = f x :=
            ⟨fun x => if hx : f x ∈ B then ⟨f x, hx⟩ else ⟨f u0, hu0⟩,
              fun x hx => by simp [hx]⟩
          have hk : (Subtype.val ∘ k) =ᶠ[(u : Filter U)] f := by
            filter_upwards [hB] with x hx
            exact hk0 x hx
          have hkt : Tendsto k (u : Filter U) (F.comap Subtype.val) :=
            Filter.tendsto_comap_iff.2 (hf.congr' hk.symm)
          refine ⟨Quotient.mk _ ⟨k, hkt⟩, ?_⟩
          show (Quotient.mk (BlassSetoid _ F)
            ⟨Subtype.val ∘ k, Filter.tendsto_comap.comp hkt⟩ : BlassHom _ F) = _
          exact Quotient.sound hk
        rcases u.mem_or_compl_mem (f ⁻¹' A) with hA | hA
        · exact Or.inl (key A hA)
        · exact Or.inr (key Aᶜ hA)
  · intro J u
    refine ⟨?_, ?_⟩
    · intro I F hF g
      obtain ⟨⟨g', hg'⟩, rfl⟩ := Quotient.exists_rep g
      show (u : Filter J) ≤ ⨆ _ : Fin 1, Filter.map g' F
      rw [iSup_const]
      haveI := hF
      exact (u.unique hg').ge
    · intro m I F fs hc
      have key : ∃ k, (u : Filter J) ≤ blassMapFilter (fs k) := by
        by_contra hno
        push_neg at hno
        have : ∀ k, ∃ S, S ∈ blassMapFilter (fs k) ∧ S ∉ (u : Filter J) := by
          intro k
          have := hno k
          rw [Filter.le_def] at this
          push_neg at this
          exact this
        choose S hS1 hS2 using this
        have h1 : (⋃ k, S k) ∈ (u : Filter J) :=
          Filter.le_def.1 hc _ (Filter.mem_iSup.2 (fun k =>
            Filter.mem_of_superset (hS1 k) (Set.subset_iUnion S k)))
        have h2 : (⋂ k, (S k)ᶜ) ∈ (u : Filter J) :=
          (Filter.iInter_mem).2 (fun k => (u.mem_or_compl_mem (S k)).resolve_left (hS2 k))
        have h3 : (∅ : Set J) ∈ (u : Filter J) := by
          filter_upwards [h1, h2] with x hx1 hx2
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx1
          exact (Set.mem_iInter.1 hx2 k) hk
        exact u.neBot.ne (Filter.empty_mem_iff_bot.1 h3)
      obtain ⟨k, hk⟩ := key
      refine ⟨k, ?_, ?_⟩
      · obtain ⟨⟨g', hg'⟩, hg⟩ := Quotient.exists_rep (fs k)
        rw [← hg] at hk
        have hk' : (u : Filter J) ≤ Filter.map g' (F k) := hk
        refine ⟨fun h0 => ?_⟩
        rw [h0, Filter.map_bot] at hk'
        exact u.neBot.ne (le_bot_iff.1 hk')
      · show (u : Filter J) ≤ ⨆ _ : Fin 1, blassMapFilter (fs k)
        rw [iSup_const]
        exact hk
  · intro obj map hpt I F x
    obtain ⟨hid, hcomp, hpb, hcov⟩ := hpt
    have hsingle : ∀ B : Set I, B ∈ F →
        ∃ y : obj (F.comap (Subtype.val : B → I)), map (blassIncl F B) y = x := by
      intro B hB
      have hc : IsBlassCover (I := fun _ : Fin 1 => ↥B) (F := fun _ => F.comap Subtype.val) F
          (fun _ => blassIncl F B) := by
        show F ≤ ⨆ _ : Fin 1, Filter.map Subtype.val (F.comap (Subtype.val : B → I))
        rw [iSup_const, Filter.map_comap, Subtype.range_coe]
        exact le_inf le_rfl (Filter.le_principal_iff.2 hB)
      obtain ⟨_, y, hy⟩ := @hcov I F 1 (fun _ => ↥B) (fun _ => F.comap Subtype.val)
        (fun _ => blassIncl F B) hc x
      exact ⟨y, hy⟩
    obtain ⟨P, hP⟩ : ∃ P : Set I → Prop, ∀ B, P B ↔
        ∃ y : obj (F.comap (Subtype.val : B → I)), map (blassIncl F B) y = x :=
      ⟨fun B => ∃ y : obj (F.comap (Subtype.val : B → I)), map (blassIncl F B) y = x,
        fun B => Iff.rfl⟩
    have hsup : ∀ A B : Set I, A ⊆ B → P A → P B := by
      intro A B hAB hA
      obtain ⟨y, hy⟩ := (hP A).1 hA
      rw [hP]
      have ht : Tendsto (Set.inclusion hAB) (F.comap (Subtype.val : A → I))
          (F.comap (Subtype.val : B → I)) :=
        Filter.tendsto_comap_iff.2 Filter.tendsto_comap
      obtain ⟨j, hj⟩ : ∃ j : BlassHom (F.comap (Subtype.val : A → I))
          (F.comap (Subtype.val : B → I)), j = Quotient.mk (BlassSetoid _ _)
            ⟨Set.inclusion hAB, ht⟩ := ⟨_, rfl⟩
      refine ⟨map j y, ?_⟩
      have e : blassComp (blassIncl F B) j = blassIncl F A := by rw [hj]; rfl
      exact (hcomp (blassIncl F B) j y).symm.trans (by rw [e]; exact hy)
    have hinter : ∀ A B : Set I, P A → P B → P (A ∩ B) := by
      intro A B hA hB
      rw [hP] at hA hB ⊢
      exact hpb A B x hA hB
    have hempty : ¬ P ∅ := by
      intro h
      obtain ⟨y, _⟩ := (hP ∅).1 h
      have hc : IsBlassCover (m := 0) (I := fun _ => PUnit) (F := fun _ => ⊥)
          (F.comap (Subtype.val : (∅ : Set I) → I)) (fun k => k.elim0) := by
        unfold IsBlassCover
        rw [Filter.filter_eq_bot_of_isEmpty (F.comap (Subtype.val : (∅ : Set I) → I))]
        exact bot_le
      obtain ⟨k, _⟩ := @hcov _ _ 0 (fun _ => PUnit) (fun _ => ⊥) (fun k => k.elim0) hc y
      exact k.elim0
    have hdich : ∀ A : Set I, P A ∨ P Aᶜ := by
      intro A
      obtain ⟨S, hS0, hS1⟩ : ∃ S : Fin 2 → Set I, S 0 = A ∧ S 1 = Aᶜ :=
        ⟨fun k => if k = 0 then A else Aᶜ, by simp, by simp⟩
      have hc : IsBlassCover (I := fun k : Fin 2 => ↥(S k))
          (F := fun k => F.comap Subtype.val) F (fun k => blassIncl F (S k)) := by
        show F ≤ ⨆ k : Fin 2, Filter.map Subtype.val (F.comap (Subtype.val : S k → I))
        apply Filter.le_def.2
        intro T hT
        rw [Filter.mem_iSup] at hT
        have h0 := hT 0
        have h1 := hT 1
        rw [Filter.mem_map, Filter.mem_comap] at h0 h1
        obtain ⟨V, hV, hV'⟩ := h0
        obtain ⟨W, hW, hW'⟩ := h1
        filter_upwards [hV, hW] with i hiV hiW
        by_cases hi : i ∈ A
        · have hi0 : i ∈ S 0 := by rw [hS0]; exact hi
          exact @hV' ⟨i, hi0⟩ hiV
        · have hi1 : i ∈ S 1 := by rw [hS1]; exact hi
          exact @hW' ⟨i, hi1⟩ hiW
      obtain ⟨k, y, hy⟩ := @hcov I F 2 (fun k => ↥(S k)) (fun k => F.comap Subtype.val)
        (fun k => blassIncl F (S k)) hc x
      have hk : P (S k) := (hP _).2 ⟨y, hy⟩
      fin_cases k
      · left; rw [← hS0]; exact hk
      · right; rw [← hS1]; exact hk
    obtain ⟨f, hf⟩ : ∃ f : Filter I, ∀ A, A ∈ f ↔ P A :=
      ⟨{ sets := {A | P A}
         univ_sets := (hP _).2 (hsingle _ Filter.univ_mem)
         sets_of_superset := fun hA hAB => hsup _ _ hAB hA
         inter_sets := fun hA hB => hinter _ _ hA hB }, fun A => Iff.rfl⟩
    refine ⟨Ultrafilter.ofComplNotMemIff f (fun s =>
      ⟨fun h => (hf s).2 ((hdich s).resolve_right (fun h' => h ((hf _).2 h'))),
       fun hs hsc => hempty (by
        have := hinter _ _ ((hf _).1 hs) ((hf _).1 hsc)
        rwa [Set.inter_compl_self] at this)⟩), ?_, ?_⟩
    · show f ≤ F
      exact Filter.le_def.2 (fun A hA => (hf A).2 ((hP A).2 (hsingle A hA)))
    · intro A
      show A ∈ f ↔ _
      rw [hf, hP]
