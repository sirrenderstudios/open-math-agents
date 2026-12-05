import OMAStatements.S_mo_413590

/-!
# MathOverflow 413590: inheriting the Tits system along a B-adapted homomorphism

Write `K = ker ξ`, `stab` for the normalizer of `φ(B)`, `Bhat = stab ∩ K`, `Nhat = φ(N) ∩ K`.

* `φ(G) ⊆ K`: taking `g = φ h` in the compatibility hypothesis gives
  `φ(C(ξ(φ h) w)) = φ(C(w))`; since `ker φ ≤ B` and cells are right `B`-invariant, the cell
  `C(ξ(φ h) w)` contains a representative `n` of `w`, so uniqueness of the Bruhat cell forces
  `ξ(φ h) w = w`. Hence `N.map φ ≤ K`.
* `stab.map ξ = ξ.range`: for `g ∈ H` pick `h` with `g φ(B) g⁻¹ = φ(h) φ(B) φ(h)⁻¹`; then
  `φ(h)⁻¹ g ∈ stab` and has the same image under `ξ` as `g`.
* `πhat(φ n) = π n` is well defined because `ker φ ≤ B` and `ker π = B ∩ N`.
* For `s ∈ Bhat` the compatibility hypothesis (with `h = 1`) shows that conjugation by `s`
  preserves every `φ(C(w))`; hence the new cells are exactly `φ(C(w)) · Bhat`.
* The Tits axioms for `(Bhat, Nhat)` then follow from those of `(B, N)`: generation via
  `B ⊔ N = ⊤` pulled back along `φ`; the kernel and `simple_conj` use self-normalization of `B`
  (an element whose image normalizes `φ(B)` normalizes `B · ker φ = B`); `simple_mul` is
  transported through the cell description.
-/

namespace OMA.S_mo_413590

section W4
open scoped Pointwise

lemma w4cell {G W : Type*} [Group G] [Group W] {B N : Subgroup G} {π : N →* W} {w : W} {x : G} :
    x ∈ bruhatCell B π w ↔ ∃ n : N, π n = w ∧ ∃ b1 ∈ B, ∃ b2 ∈ B, x = b1 * n * b2 := by
  simp only [bruhatCell, Set.mem_ofPred_eq, DoubleCoset.mem_doubleCoset, SetLike.mem_coe]

lemma w4cell_self {G W : Type*} [Group G] [Group W] {B N : Subgroup G} {π : N →* W} (n : N) :
    (n : G) ∈ bruhatCell B π (π n) :=
  w4cell.mpr ⟨n, rfl, 1, B.one_mem, 1, B.one_mem, by simp⟩

lemma w4cell_mul {G W : Type*} [Group G] [Group W] {B N : Subgroup G} {π : N →* W} {w : W} {x b : G}
    (hx : x ∈ bruhatCell B π w) (hb : b ∈ B) : x * b ∈ bruhatCell B π w := by
  obtain ⟨n, hn, b1, hb1, b2, hb2, rfl⟩ := w4cell.mp hx
  exact w4cell.mpr ⟨n, hn, b1, hb1, b2 * b, B.mul_mem hb2 hb, by simp [mul_assoc]⟩

lemma w4cell_ker {G H W : Type*} [Group G] [Group H] [Group W] {B N : Subgroup G} {π : N →* W}
    {φ : G →* H} (hker : φ.ker ≤ B) {w : W} {x y : G}
    (hx : x ∈ bruhatCell B π w) (h : φ x = φ y) : y ∈ bruhatCell B π w := by
  have : x⁻¹ * y ∈ B := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel])
  simpa using w4cell_mul hx this

lemma w4pull {G H : Type*} [Group G] [Group H] {B : Subgroup G} {φ : G →* H} (hker : φ.ker ≤ B)
    {y : G} (hy : φ y ∈ B.map φ) : y ∈ B := by
  obtain ⟨b, hb, he⟩ := Subgroup.mem_map.mp hy
  have : b⁻¹ * y ∈ B := hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel])
  simpa using B.mul_mem hb this

lemma w4L4 {G H : Type*} [Group G] [Group H] {B : Subgroup G} {φ : G →* H} (hker : φ.ker ≤ B)
    (hnorm : Subgroup.normalizer (B : Set G) = B)
    {g : G} (hg : φ g ∈ Subgroup.normalizer (B.map φ : Set H)) : g ∈ B := by
  rw [← hnorm]
  intro b
  constructor
  · intro hb
    apply w4pull hker
    have := (hg (φ b)).mp (Subgroup.mem_map_of_mem φ hb)
    simpa [map_mul, map_inv] using this
  · intro hb
    apply w4pull hker
    apply (hg (φ b)).mpr
    have := Subgroup.mem_map_of_mem φ hb
    simpa [map_mul, map_inv] using this

lemma w4conj_norm {H : Type*} [Group H] (L : Subgroup H) (s : H) :
    s ∈ Subgroup.normalizer (L : Set H) ↔ MulAut.conj s '' (L : Set H) = L := by
  constructor
  · intro hs
    ext y
    simp only [Set.mem_image, MulAut.conj_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hs z).mp hz
    · intro hy
      refine ⟨s⁻¹ * y * s, ?_, by simp [mul_assoc]⟩
      apply (hs _).mpr
      simpa [mul_assoc] using hy
  · intro he z
    constructor
    · intro hz
      rw [← he]
      exact ⟨z, hz, rfl⟩
    · intro hz
      rw [← he] at hz
      obtain ⟨z', hz', hzz⟩ := hz
      have : z' = z := by simpa [MulAut.conj_apply] using hzz
      rw [← this]
      exact hz'

lemma w4conj_pull {H : Type*} [Group H] (L : Subgroup H) (g g' : H)
    (hh : MulAut.conj g '' (L : Set H) = MulAut.conj g' '' (L : Set H)) :
    g'⁻¹ * g ∈ Subgroup.normalizer (L : Set H) := by
  rw [w4conj_norm]
  calc MulAut.conj (g'⁻¹ * g) '' (L : Set H) = MulAut.conj g'⁻¹ '' (MulAut.conj g '' (L : Set H)) := by
        rw [Set.image_image]; congr 1; funext y; simp [MulAut.conj_apply, mul_assoc]
    _ = MulAut.conj g'⁻¹ '' (MulAut.conj g' '' (L : Set H)) := by rw [hh]
    _ = L := by
        rw [Set.image_image]
        ext y; simp [MulAut.conj_apply, mul_assoc]

end W4

theorem w4main :
    ∀ {G H W : Type*} [Group G] [Group H] [Group W]
      (B N : Subgroup G) (π : N →* W) (S : Set W),
    IsTitsSystem B N π S →
    (∀ x : G, ∃! w, x ∈ bruhatCell B π w) →
    Subgroup.normalizer (B : Set G) = B →
    ∀ (φ : G →* H) (ξ : H →* MulAut W),
    φ.ker ≤ B →
    (∀ g, ∃ h, conjugatesImage B φ g h) →
    (∀ g, (ξ g) '' S = S) →
    (∀ g h, conjugatesImage B φ g h → ∀ w,
      φ '' bruhatCell B π ((ξ g) w) =
        MulAut.conj ((φ h)⁻¹ * g) '' (φ '' bruhatCell B π w)) →
    let K := ξ.ker
    let stabilizer := Subgroup.normalizer (B.map φ : Set H)
    let Bhat := stabilizer.comap K.subtype
    let Nhat := (N.map φ).comap K.subtype
    stabilizer.map ξ = ξ.range ∧
      N.map φ ≤ K ∧
      ∃ πhat : Nhat →* W, IsTitsSystem Bhat Nhat πhat S ∧
        ∀ (n : N) (nhat : Nhat), ((nhat : K) : H) = φ n → πhat nhat = π n := by
  intro G H W _ _ _ B N π S hT huniq hnorm φ ξ hker hconj hS hcompat K stab Bhat Nhat
  have hK : ∀ g, g ∈ K ↔ ξ g = 1 := fun g => MonoidHom.mem_ker
  have hfix : ∀ g ∈ K, ∀ w, (ξ g) w = w := by
    intro g hg w; rw [(hK g).mp hg]; rfl
  have L3 : ∀ h : G, φ h ∈ K := by
    intro h
    rw [hK]
    ext w
    have e := hcompat (φ h) h rfl w
    rw [inv_mul_cancel, map_one] at e
    have e2 : φ '' bruhatCell B π ((ξ (φ h)) w) = φ '' bruhatCell B π w := by
      rw [e]; ext y; simp
    obtain ⟨n, hn⟩ := hT.weyl_surjective w
    have hmem : φ (n : G) ∈ φ '' bruhatCell B π ((ξ (φ h)) w) := by
      rw [e2]; exact ⟨n, hn ▸ w4cell_self n, rfl⟩
    obtain ⟨c, hc, hce⟩ := hmem
    have h1 := w4cell_ker hker hc hce
    have h2 : (n : G) ∈ bruhatCell B π w := hn ▸ w4cell_self n
    have := (huniq n).unique h1 h2
    simpa using this
  have Lb : ∀ b ∈ B, φ b ∈ stab := fun b hb => Subgroup.le_normalizer (Subgroup.mem_map_of_mem φ hb)
  have L5 : ∀ s ∈ K, s ∈ stab → ∀ w c, c ∈ bruhatCell B π w →
      ∃ c' ∈ bruhatCell B π w, φ c' = s * φ c * s⁻¹ := by
    intro s hsK hs w c hc
    have hci : conjugatesImage B φ s 1 := by
      unfold conjugatesImage
      rw [(w4conj_norm _ s).mp hs, map_one, map_one]
      ext y; simp
    have e := hcompat s 1 hci w
    rw [hfix s hsK w, map_one, inv_one, one_mul] at e
    have : MulAut.conj s (φ c) ∈ MulAut.conj s '' (φ '' bruhatCell B π w) :=
      Set.mem_image_of_mem _ ⟨c, hc, rfl⟩
    rw [← e] at this
    obtain ⟨c', hc', he⟩ := this
    exact ⟨c', hc', by rw [he, MulAut.conj_apply]⟩
  have WD : ∀ n n' : N, φ n = φ n' → π n = π n' := by
    intro n n' h
    have hb : ((n⁻¹ * n' : N) : G) ∈ B := hker (by simp [MonoidHom.mem_ker, h])
    have : n⁻¹ * n' ∈ π.ker := by rw [hT.weyl_kernel]; exact hb
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  have hNmem : ∀ m : Nhat, ∃ n : N, φ n = ((m : K) : H) := by
    intro m
    obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp m.2)
    exact ⟨⟨x, hx⟩, he⟩
  choose f hf using hNmem
  let πhat : Nhat →* W :=
    { toFun := fun m => π (f m)
      map_one' := by
        rw [WD (f 1) 1 (by rw [hf 1]; simp), map_one]
      map_mul' := by
        intro a b
        rw [← map_mul]
        apply WD
        simp [hf] }
  have hπhat : ∀ (n : N) (m : Nhat), ((m : K) : H) = φ n → πhat m = π n :=
    fun n m h => WD _ _ (by rw [hf, h])
  have hpm : ∀ m : Nhat, πhat m = π (f m) := fun m => rfl
  let mkN : N → Nhat := fun n => ⟨⟨φ n, L3 n⟩, Subgroup.mem_map_of_mem φ n.2⟩
  have Lcell : ∀ w (x : K), x ∈ bruhatCell Bhat πhat w ↔
      ∃ c ∈ bruhatCell B π w, ∃ t : K, t ∈ Bhat ∧ (x : H) = φ c * t := by
    intro w x
    rw [w4cell]
    constructor
    · rintro ⟨m, hm, b1, hb1, b2, hb2, rfl⟩
      have hm' : π (f m) = w := hm
      have hc : ((f m : N) : G) ∈ bruhatCell B π w := hm' ▸ w4cell_self (f m)
      obtain ⟨c', hc', he⟩ := L5 b1 b1.2 (Subgroup.mem_comap.mp hb1) w _ hc
      refine ⟨c', hc', b1 * b2, Bhat.mul_mem hb1 hb2, ?_⟩
      rw [he, hf]
      simp [mul_assoc]
    · rintro ⟨c, hc, t, ht, hx⟩
      obtain ⟨n, hn, b1, hb1, b2, hb2, rfl⟩ := w4cell.mp hc
      refine ⟨mkN n, (hπhat n (mkN n) rfl).trans hn, ⟨φ b1, L3 b1⟩,
        Subgroup.mem_comap.mpr (Lb b1 hb1), ⟨φ b2, L3 b2⟩ * t,
        Bhat.mul_mem (Subgroup.mem_comap.mpr (Lb b2 hb2)) ht, ?_⟩
      apply Subtype.ext
      simp [hx, mkN, mul_assoc]
  refine ⟨?_, ?_, πhat, ⟨?_, ?_, ?_, hT.simple_generates, hT.simple_order, ?_, ?_⟩,
    fun n m h => hπhat n m h⟩
  · apply le_antisymm (Subgroup.map_le_range (f := ξ) stab)
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, hh⟩ := hconj g
    refine ⟨(φ h)⁻¹ * g, w4conj_pull _ g (φ h) hh, ?_⟩
    rw [map_mul, map_inv, (hK _).mp (L3 h), inv_one, one_mul]
  · rintro _ ⟨n, _, rfl⟩
    exact L3 n
  · rw [eq_top_iff]
    intro k _
    have hG : ∀ h : G, (⟨φ h, L3 h⟩ : K) ∈ Bhat ⊔ Nhat := by
      intro h
      let Q : Subgroup G := ((Bhat ⊔ Nhat).map K.subtype).comap φ
      have hB : B ≤ Q := fun b hb =>
        ⟨⟨φ b, L3 b⟩, Subgroup.mem_sup_left (Subgroup.mem_comap.mpr (Lb b hb)), rfl⟩
      have hN : N ≤ Q := fun n hn =>
        ⟨⟨φ n, L3 n⟩, Subgroup.mem_sup_right (Subgroup.mem_comap.mpr (Subgroup.mem_map_of_mem φ hn)), rfl⟩
      have hle := sup_le hB hN
      rw [hT.generates] at hle
      have hQ : h ∈ Q := hle (Subgroup.mem_top h)
      obtain ⟨k', hk', he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hQ)
      have : k' = ⟨φ h, L3 h⟩ := Subtype.ext he
      rw [← this]
      exact hk'
    obtain ⟨h, hh⟩ := hconj k
    have hs : (φ h)⁻¹ * (k : H) ∈ stab := w4conj_pull _ _ _ hh
    have hsK : (φ h)⁻¹ * (k : H) ∈ K := K.mul_mem (K.inv_mem (L3 h)) k.2
    have : k = ⟨φ h, L3 h⟩ * ⟨_, hsK⟩ := Subtype.ext (by simp)
    rw [this]
    exact Subgroup.mul_mem _ (hG h) (Subgroup.mem_sup_left (Subgroup.mem_comap.mpr hs))
  · intro w
    obtain ⟨n, rfl⟩ := hT.weyl_surjective w
    exact ⟨mkN n, hπhat n _ rfl⟩
  · ext m
    rw [MonoidHom.mem_ker, Subgroup.mem_comap, hpm]
    constructor
    · intro h1
      have h2 : f m ∈ π.ker := h1
      rw [hT.weyl_kernel] at h2
      apply Subgroup.mem_comap.mpr
      show ((m : K) : H) ∈ stab
      rw [← hf m]
      exact Lb _ h2
    · intro h1
      have h2 : ((m : K) : H) ∈ stab := Subgroup.mem_comap.mp h1
      rw [← hf m] at h2
      have h3 := w4L4 hker hnorm h2
      have : f m ∈ π.ker := by rw [hT.weyl_kernel]; exact h3
      exact this
  · intro m hm w x hx
    have hm' : π (f m) ∈ S := by rwa [hpm] at hm
    rw [Lcell] at hx
    obtain ⟨c, hc, t, ht, hxe⟩ := hx
    rcases hT.simple_mul (f m) hm' w c hc with h1 | h1
    · left
      rw [Lcell]
      exact ⟨_, h1, t, ht, by simp [hxe, hf, mul_assoc]⟩
    · right
      rw [Lcell, hpm]
      exact ⟨_, h1, t, ht, by simp [hxe, hf, mul_assoc]⟩
  · intro m hm
    have hm' : π (f m) ∈ S := by rwa [hpm] at hm
    obtain ⟨b, hb, hnb⟩ := hT.simple_conj (f m) hm'
    refine ⟨⟨φ b, L3 b⟩, Subgroup.mem_comap.mpr (Lb b hb), ?_⟩
    intro hcon
    apply hnb
    apply w4L4 hker hnorm
    show _ ∈ stab
    have := Subgroup.mem_comap.mp hcon
    simpa [map_mul, map_inv, hf] using this

end OMA.S_mo_413590

theorem OMA.solution : type_of% @OMA.S_mo_413590.main := by
  exact OMA.S_mo_413590.w4main
