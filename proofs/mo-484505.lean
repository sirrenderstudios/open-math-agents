-- Upstream: statements/mo-484505.lean (declaration OMA.S_mo_484505.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_484505
import Mathlib

open OMA.S_mo_484505

theorem OMA.aux484505_sound {Atom I W : Type*} (R : W → W → Prop)
    (ht : ∀ x y z, R x y → R y z → R x z) (hw : WellFounded (fun y x => R x y))
    (V : Atom → W → Prop) {φ : IForm Atom I} (h : IPrv φ) : ∀ w, eval V R φ w := by
  induction h with
  | ax_k φ ψ => intro w; exact fun a _ => a
  | ax_s φ ψ χ => intro w; exact fun a b c => a c (b c)
  | ax_dne φ =>
    intro w
    exact fun a => Classical.byContradiction (fun hn => a hn)
  | ax_conj_elim φ i => intro w; exact fun a => a i
  | r_conj_intro ψ φ _ ih => intro w; exact fun a i => ih i w a
  | ax_K φ ψ => intro w; exact fun a b v hv => a v hv (b v hv)
  | ax_4 φ => intro w; exact fun a v hv u hu => a u (ht _ _ _ hv hu)
  | ax_lob φ =>
    intro w
    exact fun a v => hw.induction (C := fun v => R w v → eval V R φ v) v
      (fun v ih hv => a v hv (fun u hu => ih u hu (ht _ _ _ hv hu)))
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w; exact fun v _ => ih v

theorem OMA.aux484505_lob {L : Type*} (imp : L → L → L) (Pr : L → L) (Thm : L → Prop)
    (mp : ∀ p q, Thm (imp p q) → Thm p → Thm q)
    (nec : ∀ p, Thm p → Thm (Pr p))
    (hK : ∀ p q, Thm (imp (Pr (imp p q)) (imp (Pr p) (Pr q))))
    (h4 : ∀ p, Thm (imp (Pr p) (Pr (Pr p))))
    (hS : ∀ p q r, Thm (imp p (imp q r)) → Thm (imp (imp p q) (imp p r)))
    (hk : ∀ p q, Thm (imp p (imp q p)))
    (hD : ∀ φ, ∃ ψ, Thm (imp ψ (imp (Pr ψ) φ)) ∧ Thm (imp (imp (Pr ψ) φ) ψ))
    (φ : L) (hφ : Thm (imp (Pr φ) φ)) : Thm φ := by
  have comp : ∀ A B C, Thm (imp A B) → Thm (imp B C) → Thm (imp A C) := by
    intro A B C h1 h2
    exact mp _ _ (hS _ _ _ (mp _ _ (hk _ A) h2)) h1
  obtain ⟨ψ, d1, d2⟩ := hD φ
  have s3 : Thm (imp (Pr ψ) (Pr (imp (Pr ψ) φ))) := mp _ _ (hK _ _) (nec _ d1)
  have s5 : Thm (imp (Pr ψ) (imp (Pr (Pr ψ)) (Pr φ))) := comp _ _ _ s3 (hK _ _)
  have s7 : Thm (imp (Pr ψ) (Pr φ)) := mp _ _ (hS _ _ _ s5) (h4 ψ)
  have s8 : Thm (imp (Pr ψ) φ) := comp _ _ _ s7 hφ
  have s9 : Thm ψ := mp _ _ d2 s8
  exact mp _ _ s8 (nec _ s9)

theorem OMA.solution : type_of% @OMA.S_mo_484505.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Atom I φ
    exact ⟨fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h)),
      fun h => IPrv.mp h (IPrv.mp (IPrv.ax_lob _) (IPrv.nec h))⟩
  · intro Atom I φ
    exact IPrv.r_conj_intro _ _ (fun i =>
      IPrv.mp (IPrv.ax_K _ _) (IPrv.nec (IPrv.ax_conj_elim φ i)))
  · intro Atom I W R ht hw V φ w
    refine ⟨fun h => OMA.aux484505_sound R ht hw V h w, fun ψ => ?_⟩
    exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩
  · intro Atom I W a R h
    constructor
    · intro x y z hxy hyz
      have := h (fun _ u => R x u ∧ ∀ t, R u t → R x t) x
      exact (this (fun u hu hb => ⟨hu, fun t ht => (hb t ht).1⟩) y hxy).2 z hyz
    · rintro ⟨f, hf⟩
      have := h (fun _ u => ¬ ∃ n, u = f n) (f 0)
      have h1 := this (fun u hu hb => fun ⟨n, hn⟩ => hb (f (n + 1)) (hn ▸ hf n) ⟨n + 1, rfl⟩)
        (f 1) (hf 0)
      exact h1 ⟨1, rfl⟩
  · intro L imp Pr Thm mp nec hK h4 hS hk hD φ hφ
    exact OMA.aux484505_lob imp Pr Thm mp nec hK h4 hS hk hD φ hφ
