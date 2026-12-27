/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Ct.Gauss
public import QED.FourLoop.SetThree.Num.Ct.Labels
import all QED.ThreeLoopE.SetECtDensVal

/-!
# The values of the factors of the counterterms

The one-loop factor `ctOne` and the two parts `ctTwoA`, `ctTwoB` of the two-loop factors have values
that are combinations of labels of `probOne` and `probTwo`, without a massive photon and with the
factor `exp (-T a)` for one of the photons.
-/

public section

open MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.ThreeLoop QED.DimReg.F3cJet QED.Algebra.IBPCert QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE QED.ThreeLoopE.CtVal QED.ThreeLoopE.SetECert QED.ChainProof.SetEThree
open QED.ChainProof.SetECrossDom QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d T : ℝ} {m m' : ℕ} {labels : LinComb}

/-- The sign of a label of `f1a`. -/
@[expose] def sg1 (l : List ℤ) : ℤ := sgT (pl1 l)

/-- The sign of a label of `f2a` or `f2b`. -/
@[expose] def sg2 (l : List ℤ) : ℤ := sgT (pl2 l)

/-- The conditions on the table of a one-loop factor. -/
@[expose] def okOne (m : ℕ) (labels : LinComb) : Bool :=
  padOk ![0, 3] 2 [1, (m + 1 : ℕ)] [1, 0, 0, (m + 1 : ℕ)] pl1 labels

/-- The conditions on the table of the part of `f2a` of a two-loop factor. -/
@[expose] def okA (m : ℕ) (labels : LinComb) : Bool :=
  padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
    [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)] pl2 labels

/-- The conditions on the table of the part of `f2b` of a two-loop factor. -/
@[expose] def okB (m m' : ℕ) (labels : LinComb) : Bool :=
  padOk ![0, 1, 3, 4, 5] 3 [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0]
    [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)] pl2 labels

theorem le_of_padOk {K Lp : ℕ} {j : Fin K → Fin 9} {νK νL : List ℤ} {pl : List ℤ → List ℤ}
    (h : padOk j Lp νK νL pl labels = true) (q : Fin K) :
    ∀ u ∈ labels, u.1.getD q 0 ≤ νK.getD q 0 := fun u hu =>
  (of_decide_eq_true (List.all_eq_true.1 h u hu)).1 q

/-! ### The lines -/

theorem lines_one : f1aJet.g = (probOne.sec 0).lines :=
  DFunLike.ext _ _ fun _ => Fin.ext rfl

theorem lines_A : f2aJet.g = (probTwo.sec 0).lines :=
  DFunLike.ext _ _ fun _ => Fin.ext rfl

theorem lines_B : f2bJet.g = (probTwo.sec 3).lines :=
  DFunLike.ext _ _ fun _ => Fin.ext rfl

/-! ### The densities times an exponential -/

private theorem one_shift (h0 : 0 < d) (hl : okOne m labels = true) {t τ : ℝ}
    {E' : GaussForm 1 2} (H : (formOne t).Heavier E' 0 τ) (hv : E'.Valued f1aJet.g d (-1)) :
    HasVal (fun a : Fin 1 → ℝ => (Real.exp (-(τ * a 0)) : ℂ) * ctOne (m + 1 : ℕ) labels d (a 0))
      ((labels.map fun u => Poly.eval (d : ℂ) u.2 * (sg1 u.1 : ℂ) *
        E'.shiftVal f1aJet.g d (-1) τ 0 (toVec 2 u.1)
          fun b => ([1, ((m + 1 : ℕ) : ℤ)].getD b 0 - u.1.getD b 0).toNat).sum) := by
  have h := (hasVal_padShift (p := 1) (q := 1) f1aJet pad1_at pad1_update j1 gU1 gF1 (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, m + 1]) (by simp [Fin.forall_fin_two])
    (νK := [1, (m + 1 : ℕ)]) (fun b => ?_) hl
    (f := fun α => ctInt ctLine1 ctExt1 [1, 0, 0, (m + 1 : ℕ)] (ctPad1 labels) d
      (Fin.append ![α 0, 1, 1] ![α 1])) (fun α _ => ?_) h0
    (fun β => by rw [← det_formOne t]; rfl) (fun β hβ => gauss_formOne d t hβ) 0 H hv).const_mul
      (ctFac [(m + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ)] *
          ∏ i, Complex.Gamma ((![1, m + 1] : Fin 2 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, this]
      rw [h1, one_mul]
      rfl
    · rw [ctOne, eInt, mul_left_comm]
      congr 2
  · refine (f1aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, 1, 1] ![α 1]) = pad1 (mellinZeroExtend f1aJet.g α) := by
      rw [show f1aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

private theorem A_shift (h0 : 0 < d) (hl : okA m labels = true) {t τ : ℝ} (r : Fin 2)
    {E' : GaussForm 2 5} (H : (formA t).Heavier E' (Fin.castAdd 3 r) τ)
    (hv : E'.Valued f2aJet.g d (-1)) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(τ * a r)) : ℂ) *
        ctTwoA (m + 1 : ℕ) labels d (a 0) (a 1))
      ((labels.map fun u => Poly.eval (d : ℂ) u.2 * (sg2 u.1 : ℂ) *
        E'.shiftVal f2aJet.g d (-1) τ (Fin.castAdd 3 r) (toVec 5 u.1)
          fun b => ([1, 1, ((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)].getD b 0 -
            u.1.getD b 0).toNat).sum) := by
  have h := (hasVal_padShift (p := 2) (q := 3) f2aJet pad2_at pad2_update j2 gU2a gF2a (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m + 1, m + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2a ctExt2a [1, 1, 0, (m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)]
      (ctPad2 labels) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4])) (fun α _ => ?_) h0
    (fun β => by rw [← det_formA t]; rfl) (fun β hβ => gauss_formA d t hβ) r H hv).const_mul
      (ctFac [(m + 1 : ℕ), (m + 1 : ℕ), (m + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m + 1, m + 1] : Fin 5 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoA, eInt, mul_left_comm]
      congr 2
  · refine (f2aJet.pow_face _ b).trans ?_
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3, α 4]) =
        pad2 (mellinZeroExtend f2aJet.g α) := by
      rw [show f2aJet.g = Function.Embedding.refl _ from rfl, extend_refl]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

private theorem B_shift (h0 : 0 < d) (hl : okB m m' labels = true) {t τ : ℝ} (r : Fin 2)
    {E' : GaussForm 2 5} (H : (formB t).Heavier E' (Fin.castAdd 3 r) τ)
    (hv : E'.Valued f2bJet.g d (-1)) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(τ * a r)) : ℂ) *
        ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) labels d (a 0) (a 1))
      ((labels.map fun u => Poly.eval (d : ℂ) u.2 * (sg2 u.1 : ℂ) *
        E'.shiftVal f2bJet.g d (-1) τ (Fin.castAdd 3 r) (toVec 5 u.1)
          fun b => ([1, 1, ((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ), 0].getD b 0 -
            u.1.getD b 0).toNat).sum) := by
  have h := (hasVal_padShift (p := 2) (q := 2) f2bJet pad2_at pad2_update j2 gU2b gF2b (c := 4)
    (by decide) (by decide +kernel) (ν := ![1, 1, m + 1, m' + 1])
    (by simp [Fin.forall_fin_succ]) (νK := [1, 1, (m + 1 : ℕ), (m' + 1 : ℕ), 0])
    (fun b => ?_) hl
    (f := fun α => ctInt ctLine2b ctExt2b [1, 1, 0, (m + 1 : ℕ), (m' + 1 : ℕ)]
      (ctPad2 labels) d (Fin.append ![α 0, α 1, 1] ![α 2, α 3])) (fun α _ => ?_) h0
    (fun β => by rw [← det_formB t]; rfl) (fun β hβ => gauss_formB d t hβ) r H hv).const_mul
      (ctFac [(m + 1 : ℕ), (m' + 1 : ℕ)])
  · convert h.congr fun a _ => ?_ using 1
    · rw [← mul_assoc]
      have h1 : ctFac [((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ)] *
          ∏ i, Complex.Gamma ((![1, 1, m + 1, m' + 1] : Fin 4 → ℕ) i) = 1 := by
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m)
        have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero m')
        simp [ctFac, Complex.Gamma_nat_eq_factorial, Fin.prod_univ_succ]
        field_simp
      rw [h1, one_mul]
      rfl
    · rw [ctTwoB, eInt, mul_left_comm]
      congr 2
  · rw [FacetFamily.Split.Jet.pow, extend_f2b]
    fin_cases b <;> rfl
  · have h1 : extT (Fin.append ![α 0, α 1, 1] ![α 2, α 3]) =
        pad2 (mellinZeroExtend f2bJet.g α) := by
      rw [show mellinZeroExtend f2bJet.g α = _ from extend_f2b α]
      funext b
      fin_cases b <;> rfl
    rw [ctInt, h1]
    congr 2
    simp [Fin.prod_univ_succ, Fin.append, Fin.addCases]

/-! ### The values -/

variable (hd : Irr d) (h0 : 0 < d) (hT : 0 < T)
include hd h0 hT

/-- **A one-loop factor** with a massless photon. -/
theorem hasVal_one (hl : okOne m labels = true) :
    HasVal (fun a : Fin 1 → ℝ => ctOne (m + 1 : ℕ) labels d (a 0))
      (LabList.val probOne d T 0 (plainLabs sg1 labels)) := by
  have hv := (famsOne0.fine hd hT).2
  rw [probOne_sq] at hv
  have h := one_shift h0 hl (GaussForm.heavier_zero (formOne T) 0) (lines_one ▸ hv)
  simp only [GaussForm.shiftVal_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul] at h
  rw [val_plainLabs]
  simp only [Prob.val, probOne_sq]
  exact h

/-- **A one-loop factor** with a massive photon. -/
theorem hasVal_one_mass (hl : okOne m labels = true) :
    HasVal (fun a : Fin 1 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * ctOne (m + 1 : ℕ) labels d (a 0))
      (LabList.val probOne d T 1 (shiftLabs sg1 2 0 1 labels)) := by
  have hv := (famsOne1.fine hd hT).2
  rw [probOne_sq] at hv
  have h := one_shift h0 hl (heavier_sec (N := 2) (M := 0) (q := 0) T (by decide)) hv
  refine (congrArg (HasVal _) ?_).mpr h
  refine (val_shiftLabs probOne d T 1 sg1 (0 : Fin 2) [1, ((m + 1 : ℕ) : ℤ)] labels
    (le_of_padOk hl 0)).trans ?_
  rw [probOne_sq]
  rfl

/-- **The part of `f2a` of a two-loop factor** with massless photons. -/
theorem hasVal_A (hl : okA m labels = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoA (m + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 0 (plainLabs sg2 labels)) := by
  have hv := (famsTwo0.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := A_shift h0 hl 0 (GaussForm.heavier_zero (formA T) _) (lines_A ▸ hv)
  simp only [GaussForm.shiftVal_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul] at h
  rw [val_plainLabs]
  simp only [Prob.val, probTwo_sq]
  exact h

/-- **The part of `f2a` of a two-loop factor** with the massive photon `0`. -/
theorem hasVal_A_mass0 (hl : okA m labels = true) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 0)) : ℂ) *
        ctTwoA (m + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 1 (shiftLabs sg2 5 0 1 labels)) := by
  have hv := (famsTwo1.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := A_shift h0 hl 0 (heavier_sec (N := 5) (M := 0) (q := 0) T (by decide)) hv
  refine (congrArg (HasVal _) ?_).mpr h
  refine (val_shiftLabs probTwo d T 1 sg2 (0 : Fin 5)
    [1, 1, ((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)] labels (le_of_padOk hl 0)).trans ?_
  rw [probTwo_sq]
  rfl

/-- **The part of `f2a` of a two-loop factor** with the massive photon `1`. -/
theorem hasVal_A_mass1 (hl : okA m labels = true) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 1)) : ℂ) *
        ctTwoA (m + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 2 (shiftLabs sg2 5 1 1 labels)) := by
  have hv := (famsTwo2.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := A_shift h0 hl 1 (heavier_sec (N := 5) (M := 0) (q := 1) T (by decide)) hv
  refine (congrArg (HasVal _) ?_).mpr h
  refine (val_shiftLabs probTwo d T 2 sg2 (1 : Fin 5)
    [1, 1, ((m + 1 : ℕ) : ℤ), (m + 1 : ℕ), (m + 1 : ℕ)] labels (le_of_padOk hl 1)).trans ?_
  rw [probTwo_sq]
  rfl

/-- **The part of `f2b` of a two-loop factor** with massless photons. -/
theorem hasVal_B (hl : okB m m' labels = true) :
    HasVal (fun a : Fin 2 → ℝ => ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 3 (plainLabs sg2 labels)) := by
  have hv := (famsTwo3.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := B_shift h0 hl 0 (GaussForm.heavier_zero (formB T) _) (lines_B ▸ hv)
  simp only [GaussForm.shiftVal_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul] at h
  rw [val_plainLabs]
  simp only [Prob.val, probTwo_sq]
  exact h

/-- **The part of `f2b` of a two-loop factor** with the massive photon `0`. -/
theorem hasVal_B_mass0 (hl : okB m m' labels = true) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 0)) : ℂ) *
        ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 4 (shiftLabs sg2 5 0 1 labels)) := by
  have hv := (famsTwo4.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := B_shift h0 hl 0 (heavier_sec (N := 4) (M := 1) (q := 0) T (by decide)) hv
  refine (congrArg (HasVal _) ?_).mpr h
  refine (val_shiftLabs probTwo d T 4 sg2 (0 : Fin 5)
    [1, 1, ((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ), 0] labels (le_of_padOk hl 0)).trans ?_
  rw [probTwo_sq]
  rfl

/-- **The part of `f2b` of a two-loop factor** with the massive photon `1`. -/
theorem hasVal_B_mass1 (hl : okB m m' labels = true) :
    HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 1)) : ℂ) *
        ctTwoB (m + 1 : ℕ) (m' + 1 : ℕ) labels d (a 0) (a 1))
      (LabList.val probTwo d T 5 (shiftLabs sg2 5 1 1 labels)) := by
  have hv := (famsTwo5.fine hd hT).2
  rw [probTwo_sq] at hv
  have h := B_shift h0 hl 1 (heavier_sec (N := 4) (M := 1) (q := 1) T (by decide)) hv
  refine (congrArg (HasVal _) ?_).mpr h
  refine (val_shiftLabs probTwo d T 5 sg2 (1 : Fin 5)
    [1, 1, ((m + 1 : ℕ) : ℤ), (m' + 1 : ℕ), 0] labels (le_of_padOk hl 1)).trans ?_
  rw [probTwo_sq]
  rfl

end QED.FourLoop.SetThree.Num

end
