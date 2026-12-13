-- Upstream: statements/mo-415440.lean (declaration OMA.S_mo_415440.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_415440
import Mathlib

open OMA.S_mo_415440

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with | _ a => ?_
      induction b using QuotientGroup.induction_on with | _ b => ?_
      apply QuotientGroup.eq.mpr
      rw [h]
      exact Subgroup.mem_top _
    · intro h
      rw [eq_top_iff]
      intro x _
      have h1 : (QuotientGroup.mk x : P ⧸ commutator P) = QuotientGroup.mk 1 :=
        @Subsingleton.elim _ h _ _
      have h2 := QuotientGroup.eq.mp h1
      have h3 := inv_mem h2
      simpa using h3
    · intro h A _ φ
      ext x
      have h1 : x ∈ commutator P := by rw [h]; exact Subgroup.mem_top _
      have h2 := Abelianization.commutator_subset_ker φ h1
      simpa [MonoidHom.mem_ker] using h2
  · intro P G Q H _ _ _ _ i q h α
    ext x
    have h1 : i x ∈ q.ker := by rw [← h]; exact ⟨x, rfl⟩
    rw [MonoidHom.mem_ker] at h1
    simp [h1]
  · intro P G Q _ _ _ i q hi h
    exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr h)⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _
      f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε e1 e2 e3 e4 e5 e6 c1 c2 c3 c4 hα hβ hδ hε
    have c1' : ∀ x, β (f₁ x) = f₂ (α x) := fun x => DFunLike.congr_fun c1 x
    have c2' : ∀ x, γ (g₁ x) = g₂ (β x) := fun x => DFunLike.congr_fun c2 x
    have c3' : ∀ x, δ (h₁ x) = h₂ (γ x) := fun x => DFunLike.congr_fun c3 x
    have c4' : ∀ x, ε (k₁ x) = k₂ (δ x) := fun x => DFunLike.congr_fun c4 x
    have m1 : ∀ x, g₁ (f₁ x) = 1 := fun x => by
      have : f₁ x ∈ g₁.ker := by rw [← e1]; exact ⟨x, rfl⟩
      exact MonoidHom.mem_ker.mp this
    have m5 : ∀ x, h₂ (g₂ x) = 1 := fun x => by
      have : g₂ x ∈ h₂.ker := by rw [← e5]; exact ⟨x, rfl⟩
      exact MonoidHom.mem_ker.mp this
    have m6 : ∀ x, k₂ (h₂ x) = 1 := fun x => by
      have : h₂ x ∈ k₂.ker := by rw [← e6]; exact ⟨x, rfl⟩
      exact MonoidHom.mem_ker.mp this
    constructor
    · rw [injective_iff_map_eq_one]
      intro c hc
      have a1 : h₁ c = 1 := by
        apply hδ.1
        rw [c3', hc, map_one, map_one]
      have a2 : c ∈ g₁.range := by rw [e2]; exact MonoidHom.mem_ker.mpr a1
      obtain ⟨b, rfl⟩ := a2
      have a3 : β b ∈ f₂.range := by
        rw [e4]; apply MonoidHom.mem_ker.mpr; rw [← c2', hc]
      obtain ⟨a₂, ha₂⟩ := a3
      obtain ⟨a, rfl⟩ := hα a₂
      have a4 : b = f₁ a := by
        apply hβ.1
        rw [c1', ha₂]
      rw [a4, m1]
    · intro c₂
      obtain ⟨d, hd⟩ := hδ.2 (h₂ c₂)
      have a1 : k₁ d = 1 := by
        apply hε
        rw [c4', hd, m6, map_one]
      have a2 : d ∈ h₁.range := by rw [e3]; exact MonoidHom.mem_ker.mpr a1
      obtain ⟨c, rfl⟩ := a2
      have a3 : (γ c)⁻¹ * c₂ ∈ g₂.range := by
        rw [e5]; apply MonoidHom.mem_ker.mpr
        rw [map_mul, map_inv, ← c3', hd, inv_mul_cancel]
      obtain ⟨b₂, hb₂⟩ := a3
      obtain ⟨b, rfl⟩ := hβ.2 b₂
      refine ⟨c * g₁ b, ?_⟩
      rw [map_mul, c2', hb₂, mul_inv_cancel_left]
