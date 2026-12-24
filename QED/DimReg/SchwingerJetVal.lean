/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetLift
public import QED.DimReg.SchwingerJetAvg
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The value of the Schwinger density of a label

`Split.Jet.hasVal_dens`: the density of a label with powers `≤ 0`, lifted to positive powers on the
face, has the value `JetFamily.jetVal`.
-/

@[expose] public section

open MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.DilVal
open QED.DimReg.F3cJet
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.LineCont.FacetFamily

variable {N : ℕ} {F : FacetFamily N} {K : ℕ}

/-- A symbol on the face has the value `jetInt` at `λ = 0`. -/
theorem hasVal_jetIntegrand (A : JetFamily N K) (hA : A.F = F.toLineFamily) {ν : Fin N → ℤ}
    (hν : ∀ i, 1 ≤ ν i) {d : ℝ} (hd : Irr d) (m : JetSym K) :
    HasVal (A.jetIntegrand ν d 0 m) (A.jetInt ν d 0 m) := by
  classical
  obtain ⟨_, g, P, face, deg⟩ := A
  subst hA
  rw [JetFamily.jetInt, jetLin_apply]
  refine (HasVal.finset_sum m.support fun α _ => HasVal.const_mul (m.coeff α) (?_ : HasVal
    (fun x => if JetFamily.OnFace _ α then _ else 0) _)).congr fun x hx =>
      (JetFamily.jetIntegrand_eq _ ν d 0 m hx).symm
  split_ifs with h
  · refine HasVal.const_mul _ ?_
    have h1 := F.hasVal_Jline (d := d + 2 * (α none : ℕ))
      (n := ν + LineFamily.natZ (JetFamily.faceExp ⟨F.toLineFamily, g, P, face, deg⟩ α))
      (fun i => (hν i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))
      (by simpa using irr_add_two_mul hd (α none))
    rw [show ((d + 2 * (α none : ℕ) : ℝ) : ℂ) = d + 2 * α none by push_cast; rfl] at h1
    rw [lineNu_at_zero, lineD_at_zero]
    exact h1
  · exact HasVal.zero

namespace Split.Jet

variable {S : F.Split} {T : S.Jet K} {d : ℝ}

/-- The common form has a value and is continuous. -/
theorem Rep.exists_hasVal (hd : Irr d) {ν : Fin N → ℤ} (hν : ∀ i, 1 ≤ ν i)
    {f : Option ℝ → (Fin K → ℝ) → ℝ} (h : T.Rep d f) :
    (∃ v, HasVal (fun x => (∏ i, (x i : ℂ) ^ (ν i - 1)) *
      (f (some 1) (mellinZeroExtend T.g x) : ℂ)) v) ∧ ContinuousOn (fun x =>
        (∏ i, (x i : ℂ) ^ (ν i - 1)) * (f (some 1) (mellinZeroExtend T.g x) : ℂ))
          (orth (Fin N)) := by
  induction h with
  | add _ _ hf hg =>
    obtain ⟨⟨v, h1⟩, h2⟩ := hf
    obtain ⟨⟨w, h3⟩, h4⟩ := hg
    simp only [Complex.ofReal_add, mul_add]
    exact ⟨⟨_, h1.add h3⟩, h2.add h4⟩
  | term c Q a j =>
    classical
    have hm (α : List ℕ) : ∃ v, HasVal (fun x => (∏ i, (x i : ℂ) ^ (ν i - 1)) *
        ((mono α (mellinZeroExtend T.g x) * (ZPoly.eval T.U (mellinZeroExtend T.g x) ^
          (-(d / 2) - a) * 1 ^ j * Real.exp (-(1 * ZPoly.eval T.Φ (mellinZeroExtend T.g x) /
            ZPoly.eval T.U (mellinZeroExtend T.g x)))) : ℝ) : ℂ)) v := by
      obtain ⟨v, hv⟩ := S.exists_hasVal (n := fun i => ν i + (α.getD (T.g i) 0 : ℕ))
        (fun i => (hν i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))
        (d := d + 2 * a) (by simpa using irr_add_two_mul hd a)
      refine ⟨_, (hv.const_mul (if ∀ b ∉ range T.g, α.getD b 0 = 0 then 1 else 0)).congr
        fun x hx => ?_⟩
      have h1 : mono α (mellinZeroExtend T.g x) = _ :=
        prod_pow_mellinZeroExtend T.g x fun b => α.getD b 0
      have h2 (i : Fin N) : (x i : ℂ) ^ (ν i + (α.getD (T.g i) 0 : ℕ) - 1 : ℤ) =
          (x i : ℂ) ^ (ν i - 1) * (x i : ℂ) ^ α.getD (T.g i) 0 := by
        rw [add_sub_right_comm, zpow_add₀ (Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne'),
          zpow_natCast]
      rw [h1, T.faceU, T.faceΦ, schw, show -((d + 2 * a) / 2) = -(d / 2) - a by ring]
      split_ifs
      · simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_zpow,
          Complex.ofReal_pow, h2, Finset.prod_mul_distrib]
        simp only [one_mul, one_pow, mul_one, Complex.ofReal_one]
        ring
      · simp
    refine ⟨?_, ContinuousOn.mul (continuousOn_finsetProd _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn.zpow₀ _ fun x hx =>
        Or.inl (Complex.ofReal_ne_zero.2 (mem_orth.1 hx i).ne'))
      (Complex.continuous_ofReal.comp_continuousOn ?_)⟩
    · induction Q with
      | nil => exact ⟨0, by simpa [ZPoly.eval] using HasVal.zero⟩
      | cons t Q ih =>
        obtain ⟨v, h1⟩ := ih
        obtain ⟨w, h2⟩ := hm t.1
        refine ⟨_, ((h2.const_mul (c * t.2)).add h1).congr fun x _ => ?_⟩
        simp only [ZPoly.eval_cons, Option.elim_some]
        push_cast
        ring
    · have hc (P : ZPoly) : Continuous fun x : Fin N → ℝ =>
          ZPoly.eval P (mellinZeroExtend T.g x) := by
        simpa only [jetFacePoly_eval, jetPolyR_eval] using MvPolynomial.continuous_eval
          (jetPolyR N (jetFacePoly K (List.ofFn fun i => (T.g i : ℕ)) P))
      have hu := fun x hx => (T.face_mem_dom (x := x) hx).1
      exact (continuous_const.mul (hc Q)).continuousOn.mul ((((hc _).continuousOn.rpow_const
        fun x hx => .inl (hu x hx).ne').mul continuousOn_const).mul (((continuous_const.mul
          (hc _)).continuousOn.div (hc _).continuousOn fun x hx => (hu x hx).ne').neg.rexp))

theorem gaussO_one (T : S.Jet K) (d : ℝ) : T.gaussO d (some 1) = T.gauss d := by
  funext y
  simp only [gaussO, gaussT, gauss, one_mul]

/-- **Membership**: the density has a value, and it is continuous. -/
theorem exists_hasVal_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d)
    (h0 : 0 < d) : (∃ v, HasVal (T.dens n ν d) v) ∧ ContinuousOn (T.dens n ν d) (orth (Fin N)) := by
  obtain ⟨f, h1, h2⟩ := T.exists_rep h0 (T.ord n ν)
  obtain ⟨⟨v, h3⟩, h4⟩ := h1.exists_hasVal hd h.one_le
  have h5 : ∀ x ∈ orth (Fin N), T.dens n ν d x = (∏ i, (Complex.Gamma (ν i))⁻¹) *
      ((∏ i, (x i : ℂ) ^ (ν i - 1)) * (f (some 1) (mellinZeroExtend T.g x) : ℂ)) := fun x hx => by
    rw [dens, ← gaussO_one, h2 _ _ (T.face_mem_dom hx), Finset.prod_mul_distrib]
    ring
  exact ⟨⟨_, (h3.const_mul _).congr fun x hx => (h5 x hx).symm⟩,
    (continuousOn_const.mul h4).congr h5⟩

/-- **Lemma J.** The value of the density of the label `n` is `jetVal n d`, for any lift. -/
theorem hasVal_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d) (h0 : 0 < d)
    (hs : 0 < T.s n d) : HasVal (T.dens n ν d) (T.jet.jetVal n d) := by
  obtain ⟨⟨v, h1⟩, h2⟩ := exists_hasVal_dens h hd h0
  have h3 : IntegrableOn (wt (T.s n d)) (Ioi 0) :=
    (integrable_wt hs one_pos).congr_fun (fun t _ => by simp only [wt, one_mul]) measurableSet_Ioi
  have h4 := (hasVal_avg _ h3 h2 (fun x hx => (integral_wt_dens h h0 hx).1) h1).congr
    fun x hx => (integral_wt_dens h h0 hx).2
  have h5 : ∫ u in Ioi 0, wt (T.s n d) u = Real.Gamma (T.s n d) := by
    rw [Real.Gamma_eq_integral hs]
    simp only [wt, mul_comm]
  have h6 := ((hasVal_jetIntegrand T.jet rfl h.one_le hd (jetPow T.jet.P (T.ord n ν) 1)).const_mul
    (Real.Gamma (d / 2) * ((∏ i, (Complex.Gamma (ν i))⁻¹) * (-1) ^ (∑ b, T.ord n ν b)))).congr
      (g' := fun x => Real.Gamma (d / 2) * T.lpDens n ν d x) fun x _ => by
    have h7 (i : Fin N) : (x i : ℂ) ^ (lineNu T.jet.F.w ν 0 i - 1) = (x i : ℂ) ^ (ν i - 1) := by
      rw [lineNu_at_zero, ← Complex.cpow_intCast]; push_cast; rfl
    simp only [JetFamily.jetIntegrand, lpDens, h7, lineD_at_zero, Finset.prod_mul_distrib]
    change _ * (_ * jetEv _ _ (fun k => (mellinZeroExtend T.g x k : ℂ)) _) = _
    ring
  have h8 := h4.unique h6
  have h9 := T.jet.jetVal_eq_lift (p := T.pow ν) (fun b => T.pow_off ν)
    (fun i => (h.one_le i).trans (T.pow_face ν i).ge) h.le hd
  have h10 : T.pow ν ∘ T.jet.g = ν := funext (T.pow_face ν)
  have hs' : (T.jet.F.Lp * (d : ℂ) / 2 - ∑ b, (n b : ℂ)) = ((T.s n d : ℝ) : ℂ) := by
    simp only [s]
    push_cast
    rw [← mul_div_assoc]
    rfl
  have hΓ : (Real.Gamma (T.s n d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hs).ne'
  rw [h5] at h8
  convert h1 using 1
  have h11 (i : Fin N) : T.pow ν (T.jet.g i) = ν i := T.pow_face ν i
  rw [← mul_right_inj' hΓ, h8, h9, h10, hs', Complex.Gamma_ofReal, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.Gamma_ofReal]
  simp only [h11]
  field_simp
  unfold ord
  ring

end Split.Jet

end QED.DimReg.LineCont.FacetFamily
