import OMAStatements.S_mo_135107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135107.main := by
  intro A E Γ _ _ _ i π hi hker hπ s hs
  have πi : ∀ a, π (i a) = 1 := fun a => by
    rw [← MonoidHom.mem_ker, ← hker]; exact ⟨a, rfl⟩
  have mem : ∀ γ a, ∃ b, i b = s γ * i a * (s γ)⁻¹ := by
    intro γ a
    rw [← MonoidHom.mem_range, hker, MonoidHom.mem_ker]
    simp [πi]
  choose f hf using mem
  have finv : ∀ γ a, f γ⁻¹ (f γ a) = a := by
    intro γ a; apply hi; rw [hf, hf, map_inv]; group
  have finv' : ∀ γ a, f γ (f γ⁻¹ a) = a := by
    intro γ a; apply hi; rw [hf, hf, map_inv]; group
  let φ : Γ →* MulAut A :=
    { toFun := fun γ =>
        { toFun := f γ
          invFun := f γ⁻¹
          left_inv := finv γ
          right_inv := finv' γ
          map_mul' := fun a b => by apply hi; rw [map_mul, hf, hf, hf, map_mul]; group }
      map_one' := by
        ext a
        apply hi
        show i (f 1 a) = i a
        rw [hf, map_one]; group
      map_mul' := by
        intro γ δ
        ext a
        apply hi
        show i (f (γ * δ) a) = i (f γ (f δ a))
        rw [hf, hf, hf, map_mul]; group }
  refine ⟨φ, hf, ?_⟩
  have hcomp : ∀ g, i.comp (φ g).toMonoidHom = (MulAut.conj (s g)).toMonoidHom.comp i := by
    intro g; ext a; simp [φ, hf]
  let L := SemidirectProduct.lift i s hcomp
  have inj : Function.Injective L := by
    rintro ⟨a, γ⟩ ⟨b, δ⟩ h
    change i a * s γ = i b * s δ at h
    have hγ : γ = δ := by
      have := congrArg π h
      simpa [πi, hs] using this
    subst hγ
    have : i a = i b := mul_right_cancel h
    exact SemidirectProduct.ext (hi this) rfl
  have surj : Function.Surjective L := by
    intro x
    have hx : x * (s (π x))⁻¹ ∈ i.range := by
      rw [hker, MonoidHom.mem_ker]; simp [hs]
    obtain ⟨a, ha⟩ := hx
    refine ⟨⟨a, π x⟩, ?_⟩
    change i a * s (π x) = x
    rw [ha]; group
  exact ⟨MulEquiv.ofBijective L ⟨inj, surj⟩, fun a γ => rfl⟩
