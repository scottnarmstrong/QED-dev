/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussExist
public import QED.DimReg.GaussSlope
public import QED.DimReg.InsParam
public import QED.DimReg.WeightSlope

/-!
# Derivatives of values in a mass or in the external momentum

The constants of the variables are `m h + r h t` and the squared external momentum is `s + σ t`.

* `GaussForm.slope_schwP`: two families with the same exponents, at `t₀` and at another point, give
  the property `DilVal.Slope` for the densities without numerators;
* `GaussForm.hasDerivAt_val_of_dens`: the derivative of a value, for all labels with numerators, is
  the value of the density with the derivative of `gauss`.
-/

@[expose] public section

open Filter Topology Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg

namespace LineCont.WeightFamily

open QED.DimReg.LineCont

/-- Two splits by the same degree have the same second polynomial. -/
theorem wEval_split_eq {N : ℕ} {F : FacetFamily N} (S S' : F.Split) (hl : S.l = S'.l)
    (c : List ℕ → ℝ) (x : Fin N → ℝ) :
    wEval c S.U x = wEval c S'.U x ∧ wEval c S.Φ x = wEval c S'.Φ x := by
  classical
  have h (T : F.Split) (p : List ℕ × ℕ → Bool) (hU : ∀ t ∈ T.U, p t = true)
      (hΦ : ∀ t ∈ T.Φ, p t = false) : (F.G.filter p).Perm T.U := by
    refine (T.perm.filter p).trans ?_
    rw [List.filter_append, List.filter_eq_self.2 hU, List.filter_eq_nil_iff.2 (by simpa using hΦ),
      List.append_nil]
  have h' (T : F.Split) (p : List ℕ × ℕ → Bool) (hU : ∀ t ∈ T.U, p t = false)
      (hΦ : ∀ t ∈ T.Φ, p t = true) : (F.G.filter p).Perm T.Φ := by
    refine (T.perm.filter p).trans ?_
    rw [List.filter_append, List.filter_eq_self.2 hΦ, List.filter_eq_nil_iff.2 (by simpa using hU),
      List.nil_append]
  let p (t : List ℕ × ℕ) : Bool := decide (∑ i : Fin N, t.1.getD i 0 = S.l)
  have p1 (t) (ht : t ∈ S.U) : p t = true := decide_eq_true (S.degU t ht)
  have p2 (t) (ht : t ∈ S.Φ) : p t = false := decide_eq_false (by rw [S.degΦ t ht]; omega)
  have p3 (t) (ht : t ∈ S'.U) : p t = true := decide_eq_true (by rw [S'.degU t ht, hl])
  have p4 (t) (ht : t ∈ S'.Φ) : p t = false := decide_eq_false (by rw [S'.degΦ t ht, hl]; omega)
  have h1 := (h S p p1 p2).symm.trans (h S' p p3 p4)
  have h2 := (h' S (fun t => !p t) (fun t ht => by rw [p1 t ht]; rfl)
    fun t ht => by rw [p2 t ht]; rfl).symm.trans
      (h' S' (fun t => !p t) (fun t ht => by rw [p3 t ht]; rfl) fun t ht => by rw [p4 t ht]; rfl)
  exact ⟨(h1.map _).sum_eq, (h2.map _).sum_eq⟩

end LineCont.WeightFamily

namespace GaussForm

open LineCont.WeightFamily

variable {L K N : ℕ} {E : GaussForm L K} {r : Fin K → ℝ} {g : Fin N ↪ Fin K} {d s σ t₀ t₁ : ℝ}

/-- The density without numerators in terms of `gauss`. -/
theorem schwP_eq (hE : ∀ h, (E.B h).IsSymm) (n : Fin N → ℤ) (d t : ℝ) {x : Fin N → ℝ}
    (hU : 0 < MvPolynomial.eval (mellinZeroExtend g x) E.polyU) : E.schwP r g s σ n d t x =
      (((∏ i, x i ^ (n i - 1)) * (E.aff r t).gauss d (s + σ * t) (mellinZeroExtend g x) : ℝ) :
        ℂ) := by
  rw [(E.aff r t).gauss_eq_rep d _ hE hU, schwP, rep]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one, one_mul, add_zero,
    Nat.cast_zero, sub_zero, polyU_aff, mul_assoc]

/-- **Densities without numerators**, from families with the same exponents at two points. -/
theorem slope_schwP (hE : ∀ h, (E.B h).IsSymm) (A₀ : (E.aff r t₀).Family g (s + σ * t₀))
    (A₁ : (E.aff r t₁).Family g (s + σ * t₁)) (hF : A₁.W.F = A₀.W.F) (ht : t₁ ≠ t₀)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) (hd : Irr d) (h0 : 0 < d) :
    Slope (E.schwP r g s σ n d) t₀ := by
  obtain ⟨⟨F, c₀, p₀⟩, S₀, l₀, u₀, v₀⟩ := A₀
  obtain ⟨⟨F₁, c₁, p₁⟩, S₁, l₁, u₁, v₁⟩ := A₁
  obtain rfl : F₁ = F := hF
  obtain ⟨c, b, pos, h1, h2, h3⟩ := exists_line (c₁ := c₁) (t₀ := t₀) p₀ S₀.toSplit t₁
  refine (slope_schw pos S₀.toSplit h1 h2 hn hd h0).congr ?_
  filter_upwards [h3] with t h3 x hx
  have hU : 0 < MvPolynomial.eval (mellinZeroExtend g x) E.polyU := by
    rw [eval_polyU]
    exact (S₀.U_pos hx).trans_eq (u₀ x hx).symm
  have h4 := wEval_split_eq S₁.toSplit S₀.toSplit (l₁.trans l₀.symm) c₁ x
  have h5 := u₀ x hx
  have h6 := v₀ x hx
  have h7 := v₁ x hx
  have h8 : 0 < wEval c₀ S₀.U x := S₀.U_pos hx
  change _ = wEval c₀ S₀.U x at h5
  change _ = wEval c₀ S₀.Φ x at h6
  change _ = wEval c₁ S₁.Φ x at h7
  rw [h4.2] at h7
  have hQ (t : ℝ) : (E.aff r t).Q (mellinZeroExtend g x) = E.Q (mellinZeroExtend g x) := rfl
  rw [hQ] at h5 h6
  rw [hQ] at h7
  rw [h5] at h6 h7
  rw [schwP_eq hE n d t hU, gauss, hQ, h5]
  change (((∏ i, x i ^ (n i - 1)) * wEval (c t) S₀.U x ^ (-(d / 2)) *
    Real.exp (-(wEval (c t) S₀.Φ x / wEval (c t) S₀.U x)) : ℝ) : ℂ) = _
  rw [(h3 x).1, (h3 x).2, mul_assoc, neg_div]
  congr 4
  rw [sum_extend_mul]
  simp only [m_aff] at h6 h7 ⊢
  rw [← h6, ← h7]
  have h9 (t : ℝ) : ∑ i, x i * (E.m (g i) + r (g i) * t) =
      ∑ i, x i * E.m (g i) + t * ∑ i, x i * r (g i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h9]
  have h10 : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht
  field_simp
  ring

/-- `gauss` is smooth in the parameter and the variables. -/
theorem contDiffOn_gauss_aff (E : GaussForm L K) (r : Fin K → ℝ) (d s σ : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => ((E.aff r p.1).gauss d (s + σ * p.1) p.2 : ℂ))
      (univ ×ˢ E.dom) := by
  have h1 {f : (Fin K → ℝ) → ℝ} (h : ContDiffOn ℝ ⊤ f E.dom) :
      ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => f p.2) (univ ×ˢ E.dom) :=
    h.comp contDiffOn_snd fun p hp => hp.2
  have h2 : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => p.1) (univ ×ˢ E.dom) := contDiffOn_fst
  have h3 (h : Fin K) : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin K → ℝ) => p.2 h) (univ ×ˢ E.dom) :=
    h1 (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) h).contDiff.contDiffOn
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.mul
    (h1 (f := fun y => (loopBlock (E.Q y)).det ^ (-d / 2)) fun y hy =>
      ((E.contDiff_det_Q.contDiffAt).rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt)
    (ContDiffOn.exp (ContDiffOn.sub (ContDiffOn.neg (ContDiffOn.sum fun h _ =>
      (h3 h).mul (contDiffOn_const.add (contDiffOn_const.mul h2))))
        ((contDiffOn_const.add (contDiffOn_const.mul h2)).mul (h1 E.contDiffOn_schur)))))

/-- The derivative of `gauss` in the parameter. -/
theorem hasDerivAt_gauss_aff (E : GaussForm L K) (r : Fin K → ℝ) (d s σ t : ℝ) (y : Fin K → ℝ) :
    HasDerivAt (fun t => ((E.aff r t).gauss d (s + σ * t) y : ℂ))
      (-(∑ h, (r h : ℂ) * (y h * (E.aff r t).gauss d (s + σ * t) y) +
        ((σ * schur (E.Q y) : ℝ) : ℂ) * (E.aff r t).gauss d (s + σ * t) y)) t := by
  have h1 : (fun t => ((E.aff r t).gauss d (s + σ * t) y : ℂ)) = fun t =>
      (((loopBlock (E.Q y)).det ^ (-d / 2) * Real.exp (-(∑ h, y h * E.m h) - s * schur (E.Q y) -
        t * (∑ h, r h * y h + σ * schur (E.Q y))) : ℝ) : ℂ) := by
    funext t
    have h2 : ∑ h, y h * (E.m h + r h * t) = ∑ h, y h * E.m h + t * ∑ h, r h * y h := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (((loopBlock (E.Q y)).det ^ (-d / 2) * Real.exp (-(∑ h, y h * (E.m h + r h * t)) -
      (s + σ * t) * schur (E.Q y)) : ℝ) : ℂ) = _
    rw [h2]
    congr 3
    ring
  have h3 := ((((hasDerivAt_id' t).mul_const (∑ h, r h * y h + σ * schur (E.Q y))).const_sub
    (-(∑ h, y h * E.m h) - s * schur (E.Q y))).exp.const_mul
      ((loopBlock (E.Q y)).det ^ (-d / 2))).ofReal_comp
  have h4 := congrFun h1 t
  rw [h1]
  refine h3.congr_deriv ?_
  rw [h4]
  have h5 : ∀ G : ℂ, ∑ h, (r h : ℂ) * (y h * G) = (∑ h, (r h : ℂ) * y h) * G := fun G => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [h5]
  push_cast
  ring

/-- **The derivative of a value** is the value of the density with the derivative of `gauss`. -/
theorem hasDerivAt_val_of_dens (hd : Irr d) (h0 : 0 < d)
    (hl : ∀ᶠ t in 𝓝 t₀, (E.aff r t).Lines g (s + σ * t))
    (hv : ∀ᶠ t in 𝓝 t₀, (E.aff r t).Valued g d (s + σ * t))
    (A₀ : (E.aff r t₀).Family g (s + σ * t₀)) (A₁ : (E.aff r t₁).Family g (s + σ * t₁))
    (hF : A₁.W.F = A₀.W.F) (ht : t₁ ≠ t₀) {n : Fin K → ℤ} (hn : Off g n) {k : Fin K → ℕ}
    (hk : Lift g n k) {w : ℂ} (hw : HasVal (densOf g n k fun y =>
      -(∑ h, (r h : ℂ) * (y h * (E.aff r t₀).gauss d (s + σ * t₀) y) +
        ((σ * schur (E.Q y) : ℝ) : ℂ) * (E.aff r t₀).gauss d (s + σ * t₀) y)) w) :
    HasDerivAt (fun t => (E.aff r t).val g d (s + σ * t) n) w t₀ := by
  have hl₀ := hl.self_of_nhds
  have hE : ∀ h, (E.B h).IsSymm := hl₀.symm
  have hdom : ∀ x ∈ orth (Fin N), mellinZeroExtend g x ∈ E.dom := fun x hx =>
    hl₀.mem_dom (mem_orth.1 hx)
  have h1 : Slope (fun t => (E.aff r t).dens g d (s + σ * t) n k) t₀ := by
    refine slope_dens hE (fun x hx => ?_) (fun m a hm => ?_) hk
    · rw [eval_polyU]
      exact hdom x hx
    · refine slope_schwP hE A₀ A₁ hF ht hm ?_ (by positivity)
      have := irr_add_two_mul hd a
      push_cast
      exact this
  refine h1.hasDerivAt (hv.mono fun t ht => ht.isVal hn k hk) (fun x hx => ?_) hw
  exact (hasDerivAt_insPow E.isOpen_dom (E.contDiffOn_gauss_aff r d s σ)
    (fun t y _ => E.hasDerivAt_gauss_aff r d s σ t y) k t₀ (hdom x hx)).const_mul _

end GaussForm

end QED.DimReg
