-- Upstream: statements/mo-489220.lean (declaration OMA.S_mo_489220.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489220
import Mathlib

namespace OMA.S_mo_489220

theorem predS {n : Nat} (hn : 2 <= n) (k : Nat) (h : k+1 < n) :
    cyclicPred hn ⟨k+1, h⟩ = ⟨k, by omega⟩ := by
  apply Fin.ext
  show (k+1+n-1) % n = k
  rw [show k+1+n-1 = k+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show k < n by omega)]

theorem pred0 {n : Nat} (hn : 2 <= n) : cyclicPred hn ⟨0, by omega⟩ = ⟨n-1, by omega⟩ := by
  apply Fin.ext
  show (0+n-1) % n = n-1
  rw [Nat.mod_eq_of_lt (show 0+n-1 < n by omega)]
  omega

theorem predInj {n : Nat} (hn : 2 <= n) : Function.Injective (cyclicPred hn) := by
  intro a b h
  have h2 : (a.val + n - 1) % n = (b.val + n - 1) % n := congrArg Fin.val h
  have h3 : (a.val + (n-1)) % n = (b.val + (n-1)) % n := by
    rwa [show a.val + (n-1) = a.val+n-1 by omega, show b.val + (n-1) = b.val+n-1 by omega]
  have h4 := Nat.ModEq.add_right_cancel' (n-1) h3
  apply Fin.ext
  rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h4

def tp {M : Type*} [CommMonoid M] (n : Nat) (t : Fin n -> M) (j : Nat) : M :=
  if hj : j < n then t ⟨j, hj⟩ else 1

def pp {M : Type*} [CommMonoid M] (n : Nat) (t : Fin n -> M) (k : Nat) : M :=
  ∏ j ∈ Finset.range (k+1), tp n t j

theorem alb {G A : Type} [CommGroup G] [CommGroup A] (p : G →* A)
    (hp : Function.Surjective p) : HasAlbaneseProperty p := by
  intro B _ psi hk
  have hk' : p.ker ≤ psi.ker := fun g hg => (MonoidHom.mem_ker).2 (hk g ((MonoidHom.mem_ker).1 hg))
  refine ⟨p.liftOfRightInverse (Function.surjInv hp) (Function.rightInverse_surjInv hp) ⟨psi, hk'⟩,
    fun g => p.liftOfRightInverse_comp_apply _ _ ⟨psi, hk'⟩ g, ?_⟩
  intro phi hphi
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := hp x
  rw [hphi g, p.liftOfRightInverse_comp_apply _ _ ⟨psi, hk'⟩ g]

theorem part1 (R : Type) [CommRing R] (n : Nat) (hn : 2 <= n) :
      (∀ t1 t2 : Rˣ, diagUnits R n (t1 * t2) = fun i => diagUnits R n t1 i * diagUnits R n t2 i) ∧
      (∀ t1 t2 : Rˣ, diagUnits R n t1 = diagUnits R n t2 -> t1 = t2) ∧
      (∀ u v : Fin n -> Rˣ,
        cycleCoboundary R hn (fun i => u i * v i) =
          fun i => cycleCoboundary R hn u i * cycleCoboundary R hn v i) ∧
      (∀ u : Fin n -> Rˣ,
        (∀ i : Fin n, cycleCoboundary R hn u i = 1) <-> ∃ t : Rˣ, u = diagUnits R n t) ∧
      (∀ t1 t2 : Fin n -> Rˣ,
        loopHolonomy R n (fun i => t1 i * t2 i) = loopHolonomy R n t1 * loopHolonomy R n t2) ∧
      (∀ t : Fin n -> Rˣ,
        loopHolonomy R n t = 1 <-> ∃ u : Fin n -> Rˣ, cycleCoboundary R hn u = t) ∧
      (∀ t1 t2 : Rˣ,
        holonomySection R n (t1 * t2) =
          fun i => holonomySection R n t1 i * holonomySection R n t2 i) ∧
      (∀ t : Rˣ, loopHolonomy R n (holonomySection R n t) = t) := by
  refine ⟨fun _ _ => rfl, fun t1 t2 h => congrFun h ⟨0, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    funext i
    simp only [cycleCoboundary, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · intro u
    constructor
    · intro h
      have key : ∀ k (hk : k < n), u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have h1 := h ⟨k+1, hk⟩
          simp only [cycleCoboundary] at h1
          rw [predS hn k hk, mul_inv_eq_one] at h1
          rw [h1]
          exact ih (by omega)
      exact ⟨u ⟨0, by omega⟩, funext fun i => key i.val i.isLt⟩
    · rintro ⟨t, rfl⟩ i
      simp [cycleCoboundary, diagUnits]
  · intro t1 t2
    exact Finset.prod_mul_distrib
  · intro t
    constructor
    · intro h
      refine ⟨fun i => pp n t i.val, funext fun i => ?_⟩
      simp only [cycleCoboundary]
      obtain ⟨k, hk⟩ := i
      cases k with
      | zero =>
        rw [pred0 hn]
        have hf : pp n t (n-1) = 1 := by
          unfold pp
          rw [show n-1+1 = n by omega, ← Fin.prod_univ_eq_prod_range (tp n t) n, ← h]
          exact Finset.prod_congr rfl (fun i _ => dif_pos i.isLt)
        show pp n t 0 * (pp n t (n-1))⁻¹ = t ⟨0, hk⟩
        rw [hf, inv_one, mul_one]
        unfold pp
        rw [Finset.prod_range_one]
        exact dif_pos hk
      | succ k =>
        rw [predS hn k hk]
        show pp n t (k+1) * (pp n t k)⁻¹ = t ⟨k+1, hk⟩
        unfold pp
        rw [Finset.prod_range_succ (fun j => tp n t j) (k+1), mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
        exact dif_pos hk
    · rintro ⟨u, rfl⟩
      show ∏ i, (u i * (u (cyclicPred hn i))⁻¹) = 1
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        Fintype.prod_bijective (cyclicPred hn) (Finite.injective_iff_bijective.mp (predInj hn))
          (fun i => u (cyclicPred hn i)) u (fun _ => rfl), mul_inv_cancel]
  · intro t1 t2
    funext i
    simp only [holonomySection]
    split_ifs <;> simp
  · intro t
    unfold loopHolonomy
    rw [Fintype.prod_eq_single ⟨0, by omega⟩ (fun x hx => ?_)]
    · simp [holonomySection]
    · simp only [holonomySection]
      rw [if_neg]
      intro h0
      exact hx (Fin.ext h0)

theorem part2 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (n : Nat) (hn : 2 <= n) :
      (∀ t : Rˣ,
        mapUnitTuple f (diagUnits R n t) = diagUnits S n (Units.map f.toMonoidHom t)) ∧
      (∀ u : Fin n -> Rˣ,
        mapUnitTuple f (cycleCoboundary R hn u) = cycleCoboundary S hn (mapUnitTuple f u)) ∧
      (∀ t : Fin n -> Rˣ,
        Units.map f.toMonoidHom (loopHolonomy R n t) = loopHolonomy S n (mapUnitTuple f t)) ∧
      (∀ t : Rˣ,
        mapUnitTuple f (holonomySection R n t) =
          holonomySection S n (Units.map f.toMonoidHom t)) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro u
    funext i
    simp [mapUnitTuple, cycleCoboundary]
  · intro t
    simp only [loopHolonomy, map_prod]
    rfl
  · intro t
    funext i
    simp only [mapUnitTuple, holonomySection]
    split_ifs <;> simp

theorem part6 (G A A' : Type) [CommGroup G] [CommGroup A] [CommGroup A']
      (p : G →* A) (p' : G →* A') (hp : Function.Surjective p) (hp' : Function.Surjective p')
      (hk : ∀ g : G, p g = 1 <-> p' g = 1) :
      ∃! theta : A →* A', (∀ g : G, theta (p g) = p' g) ∧ Function.Bijective theta := by
  obtain ⟨theta, h1, h2⟩ := alb p hp A' p' (fun g hg => (hk g).1 hg)
  refine ⟨theta, ⟨h1, ?_, ?_⟩, fun th hth => h2 th hth.1⟩
  · rw [injective_iff_map_eq_one]
    intro a ha
    obtain ⟨g, rfl⟩ := hp a
    rw [h1] at ha
    exact (hk g).2 ha
  · intro y
    obtain ⟨g, rfl⟩ := hp' y
    exact ⟨p g, h1 g⟩

end OMA.S_mo_489220

open OMA.S_mo_489220 in
theorem OMA.solution : type_of% @OMA.S_mo_489220.main :=
  ⟨part1, part2, fun n _ => by simp [dualGraphBetti], fun V hV => by simp only [dualGraphBetti]; omega,
    fun G A _ _ p hp => alb p hp, part6,
    fun G Gred A _ _ _ q p hq hp => ⟨alb _ (hp.comp hq), fun x _ => by
      obtain ⟨g, rfl⟩ := hq x
      exact ⟨g, by simpa using ‹p (q g) = 1›, rfl⟩⟩⟩
