/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.DimReg.SplitJet
import QED.DimReg.LineFaceTransfer

/-!
# Unit values of facet families: products and faces

`FacetFamily.one` is the value of a facet family at unit powers, with its Gamma factors.

* `FacetFamily.Split.hasVal_one`: it is the value of the Schwinger density at unit powers.
* `FacetFamily.Split.one_mul`: if `U = U₁ U₂` and `Φ = Φ₁ U₂ + U₁ Φ₂` in separate variables, the
  value is the product of the two values. The product has no other normalization.
* `JetFamily.certVal_eq_one`: a label with entries `0` and `1` has the value of its face, from the
  check `faceOneOk`.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert
open QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.DimReg.LineCont

variable {N M : ℕ}

namespace FacetFamily

/-- **Convergence far along the direction of the family**, for real start values. -/
theorem eventually_integrableOn (F : FacetFamily N) (c : Fin N → ℝ) (s : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn (fun x => (∏ i, x i ^ (c i + (F.w i : ℝ) * l.re - 1)) *
      F.G.eval x ^ (-(s + F.h * l.re))) (posOrthant N) := by
  have h : ∀ᶠ l : ℂ in atRe, ∀ u ∈ F.U,
      -(∑ i : Fin N, (u.getD i 0 : ℝ) * c i + (u.getD N 0 : ℝ) * s) < l.re :=
    (eventually_all_finite F.U.finite_toSet).2 fun u _ => TwoLoopSESector.eventually_re_gt _
  filter_upwards [h, TwoLoopSESector.eventually_re_gt 0] with l hl h0
  have hc := F.lpConvergent_of_slack (ν := fun i => ((c i + (F.w i : ℝ) * l.re : ℝ) : ℂ))
    (d := ((2 * (s + F.h * l.re) : ℝ) : ℂ)) fun u hu => by
      have h1 := hl u hu
      have h2 : (1 : ℝ) ≤ ∑ i : Fin N, (u.getD i 0 : ℝ) * F.w i + (u.getD N 0 : ℝ) * F.h := by
        exact_mod_cast F.slope u hu
      have h3 := mul_le_mul_of_nonneg_right h2 h0.le
      rw [re_slack]
      simp only [ofReal_re, mul_add, Finset.sum_add_distrib]
      rw [add_mul, Finset.sum_mul] at h3
      simp only [← mul_assoc] at h3 ⊢
      linarith
  refine IntegrableOn.congr_fun hc.norm (fun x hx => ?_) (measurableSet_posOrthant N)
  rw [norm_lpIntegrand _ _ _ hx (F.g_pos hx)]
  simp only [ofReal_re, g]
  congr 3
  ring

/-- **The value at unit powers**, with its Gamma factors. -/
@[expose] noncomputable def one (F : FacetFamily N) (d : ℂ) : ℂ := F.toLineFamily.val (fun _ => 1) d

theorem one_eq (F : FacetFamily N) {d : ℂ} (hd : Irr d) :
    F.one d = Gamma (d / 2) / Gamma (F.Lp * d / 2 - N) * F.Jline (fun _ => 1) d 0 := by
  have h := tendsto_nhds_unique (F.toLineFamily.tendsto_Iline (fun _ => 1) hd)
    ((F.toLineFamily.continuousAt_Iline_pos (fun _ => le_rfl) hd).tendsto.mono_left
      nhdsWithin_le_nhds)
  rw [one, h, LineFamily.Iline, LineFamily.normF]
  simp [lineD, lineNu, div_eq_mul_inv, toLineFamily]

namespace Split

variable {F : FacetFamily N}

/-- The unit value is the value of the Schwinger density. -/
theorem hasVal_one (S : F.Split) {d : ℝ} (hd : Irr d) (h0 : 0 < d)
    (hs : 0 < S.s (fun _ => 1) d) : HasVal (S.schw (fun _ => 1) d) (F.one d) := by
  convert S.hasVal_schw (n := fun _ => 1) (fun _ => le_rfl) hd h0 hs using 1
  rw [F.one_eq hd, ← Gamma_ofReal, ← Gamma_ofReal]
  congr 3
  · push_cast; rfl
  · simp only [s]
    push_cast
    simp [mul_div_assoc]

/-- **The value of a product** in separate variables. -/
theorem one_mul {F₁ : FacetFamily M} {F₂ : FacetFamily N} {F : FacetFamily (M + N)}
    (S₁ : F₁.Split) (S₂ : F₂.Split) (S : F.Split)
    (hU : ∀ (x : Fin M → ℝ) (y : Fin N → ℝ), S.U.eval (Fin.append x y) =
      S₁.U.eval x * S₂.U.eval y)
    (hΦ : ∀ (x : Fin M → ℝ) (y : Fin N → ℝ), S.Φ.eval (Fin.append x y) =
      S₁.Φ.eval x * S₂.U.eval y + S₁.U.eval x * S₂.Φ.eval y)
    {d : ℝ} (hd : Irr d) (h0 : 0 < d) (h₁ : 0 < S₁.s (fun _ => 1) d)
    (h₂ : 0 < S₂.s (fun _ => 1) d) (h : 0 < S.s (fun _ => 1) d) :
    F.one d = F₁.one d * F₂.one d := by
  refine (S.hasVal_one hd h0 h).unique ((((S₁.hasVal_one hd h0 h₁).prod
    (S₂.hasVal_one hd h0 h₂)).comp_equiv finSumFinEquiv).congr fun z hz => ?_)
  let x : Fin M → ℝ := fun i => z (Fin.castAdd N i)
  let y : Fin N → ℝ := fun i => z (Fin.natAdd M i)
  have hx : x ∈ orth (Fin M) := mem_orth.2 fun i => mem_orth.1 hz _
  have hy : y ∈ orth (Fin N) := mem_orth.2 fun i => mem_orth.1 hz _
  have hxy : z = Fin.append x y := (Fin.append_castAdd_natAdd (f := z)).symm
  have e1 : (z ∘ finSumFinEquiv) ∘ Sum.inl = x := rfl
  have e2 : (z ∘ finSumFinEquiv) ∘ Sum.inr = y := rfl
  have p1 := S₁.U_pos hx
  have p2 := S₂.U_pos hy
  rw [e1, e2, hxy]
  simp only [schw, hU, hΦ, sub_self, zpow_zero, Finset.prod_const_one, _root_.one_mul]
  rw [Real.mul_rpow p1.le p2.le, show -((S₁.Φ.eval x * S₂.U.eval y + S₁.U.eval x * S₂.Φ.eval y) /
    (S₁.U.eval x * S₂.U.eval y)) = -(S₁.Φ.eval x / S₁.U.eval x) + -(S₂.Φ.eval y / S₂.U.eval y) by
      field_simp; ring, Real.exp_add]
  push_cast
  ring

end Split

end FacetFamily

/-! ### Faces -/

/-- The check that the label `n` has the entries `q` on the lines `gA` of the family and `0` off
them, that `q` is `1` on the face `g` and `0` off it, and that `E` is the polynomial of the face. -/
@[expose] def faceOneOk {K : ℕ} (gA : Fin N → Fin K) (g : Fin M → Fin N) (G E : NPoly) (n q : List ℤ) :
    Bool :=
  decide ((∀ b, 0 ≤ toVec K n b) ∧ ∑ b, toVec K n b = M ∧
    (∀ i, toVec K n (gA i) = toVec N q i) ∧ (∀ i, toVec N q (g i) = 1) ∧
    ∀ j, 0 < toVec N q j → ∃ i, g i = j) &&
  ZPoly.isZeroB (jetFacePoly N (List.ofFn fun i => (g i : ℕ)) (ZPoly.ofN G) ++
    ZPoly.smul (-1) (ZPoly.ofN E)) && lineFaceHasLinearTerms N G q

/-- **A label with entries `0` and `1` has the value of its face.** -/
theorem _root_.QED.DimReg.F3cJet.JetFamily.certVal_eq_one {K : ℕ} (A : JetFamily N K)
    (E : FacetFamily M) (hL : A.F.Lp = E.Lp) {G : NPoly} (hG : A.F.S.G = G) (g : Fin M ↪ Fin N)
    (n q : List ℤ) (h : faceOneOk A.g g G E.G n q = true) {d : ℂ} (hd : Irr d) :
    A.certVal (toVec K n) d = (-1) ^ M * E.one d := by
  subst hG
  simp only [faceOneOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hs, hq, h1, ha⟩, hP⟩, hlin⟩ := h
  have ha' : ∀ j, j ∈ Set.range g ↔ 0 < toVec N q j :=
    fun j => ⟨by rintro ⟨i, rfl⟩; rw [h1]; exact one_pos, ha j⟩
  have hn : ∀ j, 0 ≤ toVec N q j := fun j => hq j ▸ h0 _
  rw [JetFamily.certVal, A.jetVal_of_nonneg h0, hs, zpow_natCast,
    show toVec K n ∘ A.g = toVec N q from funext hq,
    A.F.val_eq_val_face E.toLineFamily hL g (fun x _ => ?_) _ hn ha' (fun j hj => ?_) E.w E.h
      E.one_le_h E.eventually_integrableOn hd,
    show toVec N q ∘ g = fun _ => 1 from funext h1]
  · rfl
  · rw [← ZPoly.eval_ofN A.F.S.G, jetFacePoly_eval, ZPoly.eval_eq_of_isZeroB hP, ZPoly.eval_ofN]
    rfl
  · have H := List.all_eq_true.1 hlin j (List.mem_range.2 j.isLt)
    have hj' : ¬ 0 < q.getD j 0 := mt (ha' j).2 hj
    simp only [decide_eq_false hj', Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at H
    obtain ⟨t, ht, ⟨h2, h3⟩, h4⟩ := H
    refine ⟨t, ht, h2, h3, fun i hi hij => ?_⟩
    rcases h4 i i.isLt with h | h | h
    · exact absurd (Fin.ext h) hij
    · exact absurd ((ha' i).2 h) hi
    · exact h

end QED.DimReg.LineCont
