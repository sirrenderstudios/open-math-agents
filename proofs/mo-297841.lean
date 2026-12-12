-- Upstream: statements/mo-297841.lean (declaration OMA.S_mo_297841.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_297841
import Mathlib

open OMA.S_mo_297841

def OMA297841.g : (ℕ → Bool) → List Bool → List Bool
  | _, [] => []
  | f, b :: l => xor b (f 0) :: OMA297841.g (fun n => f (n + 1)) l

theorem OMA297841.g_g : ∀ (u : List Bool) (f : ℕ → Bool),
    OMA297841.g f (OMA297841.g f u) = u := by
  intro u
  induction u with
  | nil => intro f; simp [OMA297841.g]
  | cons a l ih => intro f; simp [OMA297841.g, ih]

theorem OMA297841.g_pre : ∀ (u v : List Bool) (f : ℕ → Bool),
    u <+: v ↔ OMA297841.g f u <+: OMA297841.g f v := by
  intro u
  induction u with
  | nil => intro v f; simp [OMA297841.g]
  | cons a l ih =>
    intro v f
    cases v with
    | nil => simp [OMA297841.g]
    | cons b m =>
      simp only [OMA297841.g, List.cons_prefix_cons]
      rw [← ih m (fun n => f (n + 1))]
      cases a <;> cases b <;> cases f 0 <;> simp

theorem OMA297841.g_inj : ∀ (i : ℕ) (f f' : ℕ → Bool),
    (∀ l, OMA297841.g f l = OMA297841.g f' l) → f i = f' i := by
  intro i
  induction i with
  | zero =>
    intro f f' h
    have := h [false]
    simpa [OMA297841.g] using this
  | succ i ih =>
    intro f f' h
    refine ih (fun n => f (n + 1)) (fun n => f' (n + 1)) ?_
    intro l
    have := h (false :: l)
    simp only [OMA297841.g, List.cons.injEq] at this
    exact this.2

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  let Φ : (ℕ → Bool) → BinaryTreeAut := fun f =>
    ⟨⟨OMA297841.g f, OMA297841.g f, fun u => OMA297841.g_g u f, fun u => OMA297841.g_g u f⟩,
      fun u v => OMA297841.g_pre u v f⟩
  have hinj : Function.Injective Φ := by
    intro f f' h
    funext i
    apply OMA297841.g_inj i
    intro l
    have := congrArg (fun x : BinaryTreeAut => x.1 l) h
    exact this
  refine ⟨?_, Φ, hinj, ?_⟩
  · intro hc
    have : Countable (ℕ → Bool) := hinj.countable
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨k, hk⟩ := he (fun n => !(e n n))
    have := congrFun hk k
    simp at this
  · intro f u
    exact OMA297841.g_g u f
