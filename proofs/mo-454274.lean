-- Upstream: statements/mo-454274.lean (declaration OMA.S_mo_454274.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_454274
import Mathlib

open OMA.S_mo_454274

theorem OMA.solution : type_of% @OMA.S_mo_454274.main := by
  intro H _ S D hfin hnt hSD hdiv
  obtain ⟨⟨s, hs⟩, hs0⟩ := exists_ne (0 : S)
  have hs0' : s ≠ 0 := fun h => hs0 (Subtype.ext h)
  have hn : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have hkill : ∀ a ∈ S, Nat.card S • a = 0 := fun a ha =>
    congrArg Subtype.val (card_nsmul_eq_zero' (G := S) (x := ⟨a, ha⟩))
  obtain ⟨d, hdD, hd⟩ := hdiv s (hSD hs) (Nat.card S) hn
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hs0
    rw [← hr ⟨s, hs⟩]
    show r s = 0
    rw [← hd, map_nsmul]
    exact card_nsmul_eq_zero'
  · rintro ⟨K, hinf, hsup⟩
    have hdmem : d ∈ S ⊔ K := hsup ▸ AddSubgroup.mem_top d
    obtain ⟨a, ha, k, hk, rfl⟩ := AddSubgroup.mem_sup.1 hdmem
    rw [nsmul_add, hkill a ha, zero_add] at hd
    have hsK : s ∈ S ⊓ K := ⟨hs, hd ▸ AddSubgroup.nsmul_mem K hk _⟩
    rw [hinf] at hsK
    exact hs0' ((AddSubgroup.mem_bot).1 hsK)
