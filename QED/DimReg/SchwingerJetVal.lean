/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetLift
public import QED.DimReg.SchwingerJetAvg
public import QED.DimReg.BareSum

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

/-- On the orthant the common form is a finite combination of Schwinger densities with positive
labels in the dimensions `d + 2 a`: a property of these that is linear holds for it. -/
theorem Rep.schw_induction {p : ((Fin N → ℝ) → ℂ) → Prop}
    (hc : ∀ f g, (∀ x ∈ orth (Fin N), f x = g x) → p f → p g) (hz : p fun _ => 0)
    (ha : ∀ f g, p f → p g → p fun x => f x + g x) (hm : ∀ (c : ℂ) f, p f → p fun x => c * f x)
    (hs : ∀ (n : Fin N → ℤ) (a : ℕ), (∀ i, 1 ≤ n i) → p (S.schw n (d + 2 * a)))
    {ν : Fin N → ℤ} (hν : ∀ i, 1 ≤ ν i) {f : Option ℝ → (Fin K → ℝ) → ℝ} (h : T.Rep d f) :
    p fun x => (∏ i, (x i : ℂ) ^ (ν i - 1)) * (f (some 1) (mellinZeroExtend T.g x) : ℂ) := by
  induction h with
  | add _ _ hf hg => simpa only [Complex.ofReal_add, mul_add] using ha _ _ hf hg
  | term c Q a j =>
    classical
    have hα (α : List ℕ) : p fun x => (∏ i, (x i : ℂ) ^ (ν i - 1)) *
        ((mono α (mellinZeroExtend T.g x) * (ZPoly.eval T.U (mellinZeroExtend T.g x) ^
          (-(d / 2) - a) * 1 ^ j * Real.exp (-(1 * ZPoly.eval T.Φ (mellinZeroExtend T.g x) /
            ZPoly.eval T.U (mellinZeroExtend T.g x)))) : ℝ) : ℂ) := by
      refine hc _ _ (fun x hx => ?_) (hm (if ∀ b ∉ range T.g, α.getD b 0 = 0 then 1 else 0) _
        (hs (fun i => ν i + (α.getD (T.g i) 0 : ℕ)) a fun i =>
          (hν i).trans (le_add_of_nonneg_right (Int.natCast_nonneg _))))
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
    induction Q with
    | nil => simpa [ZPoly.eval] using hz
    | cons t Q ih =>
      refine hc _ _ (fun x _ => ?_) (ha _ _ (hm (c * t.2) _ (hα t.1)) ih)
      simp only [ZPoly.eval_cons, Option.elim_some]
      push_cast
      ring

theorem gaussO_one (T : S.Jet K) (d : ℝ) : T.gaussO d (some 1) = T.gauss d := by
  funext y
  simp only [gaussO, gaussT, gauss, one_mul]

/-- The same induction for the density of a label. -/
theorem dens_induction {p : ((Fin N → ℝ) → ℂ) → Prop}
    (hc : ∀ f g, (∀ x ∈ orth (Fin N), f x = g x) → p f → p g) (hz : p fun _ => 0)
    (ha : ∀ f g, p f → p g → p fun x => f x + g x) (hm : ∀ (c : ℂ) f, p f → p fun x => c * f x)
    (hs : ∀ (n : Fin N → ℤ) (a : ℕ), (∀ i, 1 ≤ n i) → p (S.schw n (d + 2 * a)))
    {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (h0 : 0 < d) : p (T.dens n ν d) := by
  obtain ⟨f, h1, h2⟩ := T.exists_rep h0 (T.ord n ν)
  refine hc _ _ (fun x hx => ?_) (hm (∏ i, (Complex.Gamma (ν i))⁻¹) _
    (h1.schw_induction hc hz ha hm hs h.one_le))
  rw [dens, ← gaussO_one, h2 _ _ (T.face_mem_dom hx), Finset.prod_mul_distrib]
  ring

/-- **Membership**: the density has a value. -/
theorem exists_hasVal_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d)
    (h0 : 0 < d) : ∃ v, HasVal (T.dens n ν d) v :=
  dens_induction (p := fun f => ∃ v, HasVal f v) (fun _ _ e ⟨v, h⟩ => ⟨v, h.congr e⟩)
    ⟨0, HasVal.zero⟩ (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩)
    (fun c _ ⟨_, h⟩ => ⟨_, h.const_mul c⟩)
    (fun _ a hn => S.exists_hasVal hn (by simpa using irr_add_two_mul hd a)) h h0

theorem continuousOn_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (h0 : 0 < d) :
    ContinuousOn (T.dens n ν d) (orth (Fin N)) :=
  dens_induction (p := fun f => ContinuousOn f (orth (Fin N)))
    (fun _ _ e h => h.congr fun x hx => (e x hx).symm) continuousOn_const (fun _ _ => .add)
    (fun _ _ => continuousOn_const.mul) (fun n a _ => by
      rw [S.schw_eq]; exact continuousOn_monFn n (S.continuousOn_psi _)) h h0

/-- **Lemma J.** The value of the density of the label `n` is `jetVal n d`, for any lift. -/
theorem hasVal_dens {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d) (h0 : 0 < d)
    (hs : 0 < T.s n d) : HasVal (T.dens n ν d) (T.jet.jetVal n d) := by
  obtain ⟨v, h1⟩ := exists_hasVal_dens h hd h0
  have h3 : IntegrableOn (wt (T.s n d)) (Ioi 0) :=
    (integrable_wt hs one_pos).congr_fun (fun t _ => by simp only [wt, one_mul]) measurableSet_Ioi
  have h4 := (hasVal_avg _ h3 (continuousOn_dens h h0)
    (fun x hx => (integral_wt_dens h h0 hx).1) h1).congr fun x hx => (integral_wt_dens h h0 hx).2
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

/-- Convergence of the integral over some of the parameters. -/
theorem integrableOn_fixed_dens {P E : Type*} [Fintype P] [Fintype E] (e : Fin N ≃ P ⊕ E)
    {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (h0 : 0 < d) {a : P → ℝ} (ha : a ∈ orth P)
    (hU : ∃ m > 0, ∀ y ∈ orth E, m ≤ S.U.eval (Sum.elim a y ∘ e))
    (hΦ : ∃ c > 0, ∀ y ∈ orth E, ∑ j, y j ≤
      c * (S.Φ.eval (Sum.elim a y ∘ e) / S.U.eval (Sum.elim a y ∘ e) + ∑ i, a i)) :
    IntegrableOn (fun y => T.dens n ν d (Sum.elim a y ∘ e)) (orth E) :=
  dens_induction (p := fun f => IntegrableOn (fun y => f (Sum.elim a y ∘ e)) (orth E) volume)
    (fun _ _ e' h => h.congr_fun (fun y hy => e' _ (elim_mem e ha hy)) measurableSet_orth)
    integrableOn_zero (fun _ _ => .add) (fun c _ h => h.const_mul c)
    (fun _ a hn => S.integrableOn_fixed e (d := d + 2 * a) hn (by positivity) ha hU hΦ) h h0

/-- **Lemma J after the integration over the electron parameters.** -/
theorem hasVal_densRho {P E : Type*} [Fintype P] [Fintype E] (e : Fin N ≃ P ⊕ E)
    {n : Fin K → ℤ} {ν : Fin N → ℤ} (h : T.Lift n ν) (hd : Irr d) (h0 : 0 < d) (hs : 0 < T.s n d)
    (hU : ∀ a ∈ orth P, ∃ m > 0, ∀ y ∈ orth E, m ≤ S.U.eval (Sum.elim a y ∘ e))
    (hΦ : ∃ c > 0, ∀ a ∈ orth P, ∀ y ∈ orth E, ∑ j, y j ≤
      c * (S.Φ.eval (Sum.elim a y ∘ e) / S.U.eval (Sum.elim a y ∘ e) + ∑ i, a i)) :
    HasVal (fun a => ∫ y in orth E, T.dens n ν d (Sum.elim a y ∘ e)) (T.jet.jetVal n d) := by
  obtain ⟨c, hc, hΦ⟩ := hΦ
  exact ((hasVal_dens h hd h0 hs).comp_equiv e).proj fun a ha =>
    integrableOn_fixed_dens e h h0 ha (hU a ha) ⟨c, hc, hΦ a ha⟩

end Split.Jet

end QED.DimReg.LineCont.FacetFamily
