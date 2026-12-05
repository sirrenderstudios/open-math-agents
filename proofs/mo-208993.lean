import OMAStatements.S_mo_208993

/-!
Proof. Take the block metric
`g p u v = exp (p.1.1.1) * (dot u.1.1 v.1.1 + dot u.1.2 v.1.2) + dot u.2 v.2`,
i.e. the flat metric on every fiber plus a conformally flat Hermitian metric `exp(x₁) g₀` on the
base directions. It is smooth in `p`, symmetric, bilinear, positive definite (the conformal factor
is positive), invariant under the complex structure `J` (each block is rotation invariant), equal to
the flat metric on vertical vectors, and makes horizontal and vertical vectors orthogonal. Its
fundamental form on horizontal directions is `exp(x₁) ω₀`, which is not closed: at `p = 0` with
`u = ∂/∂x₁`, `v = ∂/∂x₂`, `w = ∂/∂y₂` (coordinates of the second base plane), only the first
cyclic term survives and equals `exp 0 * ω₀(v, w) = 1`.
-/

open OMA.S_mo_208993

theorem OMA.solution : type_of% @OMA.S_mo_208993.main := by
  refine ⟨fun p u v => Real.exp p.1.1.1 * (dot u.1.1 v.1.1 + dot u.1.2 v.1.2) + dot u.2 v.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    fun_prop
  · intro p u v
    simp only [dot]
    ring
  · intro p u v w
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring
  · intro p t u v
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro p u hu
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩ := u
    have hE := Real.exp_pos p.1.1.1
    simp only [dot]
    by_contra hle
    push Not at hle
    have ha2 := mul_self_nonneg a
    have hb2 := mul_self_nonneg b
    have hc2 := mul_self_nonneg c
    have hd2 := mul_self_nonneg d
    have he2 := mul_self_nonneg e
    have hf2 := mul_self_nonneg f
    have hS : 0 ≤ a*a + b*b + (c*c + d*d) := by linarith
    have hT : 0 ≤ e*e + f*f := by linarith
    have hES : 0 ≤ Real.exp p.1.1.1 * (a*a + b*b + (c*c + d*d)) := mul_nonneg hE.le hS
    have hT0 : e*e + f*f = 0 := by linarith
    have hES0 : Real.exp p.1.1.1 * (a*a + b*b + (c*c + d*d)) = 0 := by linarith
    have hS0 : a*a + b*b + (c*c + d*d) = 0 := by
      rcases mul_eq_zero.mp hES0 with h | h
      · exact absurd h hE.ne'
      · exact h
    have ha : a = 0 := mul_self_eq_zero.mp (by linarith)
    have hb : b = 0 := mul_self_eq_zero.mp (by linarith)
    have hc : c = 0 := mul_self_eq_zero.mp (by linarith)
    have hd : d = 0 := mul_self_eq_zero.mp (by linarith)
    have he : e = 0 := mul_self_eq_zero.mp (by linarith)
    have hf : f = 0 := mul_self_eq_zero.mp (by linarith)
    subst ha hb hc hd he hf
    exact hu rfl
  · intro p u v
    simp only [J, rot, dot]
    ring
  · intro p u v
    simp [vert, dot]
  · intro p u v
    simp [hor, vert, dot]
  · refine ⟨0, ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1)), ?_⟩
    norm_num [dHorizontal, hor, J, rot, dot]
