/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Bare
public import QED.FourLoop.SetThree.Num.Comb
public import QED.FourLoop.SetThree.Num.Ct.Density
import QED.FourLoop.SetThree.Num.LimitDim

/-!
# The vertex with one massive photon as a combination of labels

`vertexComb` is the list of the labels of the ten bare densities and of the counterterms, with each
of the three photons massive in turn, with their coefficients. The coefficients are polynomials in
the dimension `d` and the squared mass `T` with integer coefficients; those of the counterterms are
divided by `64`. The proposition `Labelled` for the sectors `prob` and this list is the theorem
`labelled`: for `d` near `4` the function `massiveAt d T` is `vertexNorm d` times the value of this
combination.
-/

@[expose] public section

open MeasureTheory Filter
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.ThreeLoop QED.DimReg.DilVal
open QED.Algebra.IBPCert QED.Algebra.CompactCert QED.ThreeLoopE QED.ThreeLoopE.SetEGauss
open QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEShp QED.ChainProof.SetEThree
open QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetEF3h QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetEF3j
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom (crossB bareRho hasVal_crossB)

namespace QED.FourLoop.SetThree.Num

/-! ### The bare densities -/

/-- The number of the first of the three sectors of a family. -/
def bareSec : Fin 10 → ℕ := ![0, 3, 6, 9, 3, 9, 12, 15, 18, 21]

/-- The labels of a bare density with the massive photon `p`. -/
noncomputable def bareLabs (f : Fin 10) (p : Fin 3) : LabList :=
  (![shiftLabs aLiftSign 9 p 1 aLabels, shiftLabs bLiftSign 9 p 1 bLabels,
    shiftLabs cLiftSign 9 p 1 cLabels, shiftLabs dLiftSign 9 p 1 dLabels,
    shiftLabs bLiftSign 9 p 1 bLabels, shiftLabs dLiftSign 9 p 1 dLabels,
    shiftLabs fgLiftSign 9 p 1 fgLabels, shiftLabs fhLiftSign 9 p 1 fhLabels,
    shiftLabs iLiftSign 9 p 1 iLabels, shiftLabs jLiftSign 9 p 1 f3jTarget] :
      Fin 10 → LabList) f

theorem sec_nine : ∀ k < 31, (prob.sec k).N + (prob.sec k).M = 9 := by decide +kernel

/-- The value of a list of products of linear forms, applied to one label. -/
noncomputable def tgtVal (d T : ℝ) (l : List Tgt) (κ : ℕ) : ℂ :=
  (l.map fun u => evL u.1 (d : ℂ) (T : ℂ) * prodVal prob d T u.2 κ).sum

private theorem tgtVal_eq {base : ℕ} {top : Fin 3 → ℕ} {q : Fin 3 → Fin 9} {νL : List ℤ}
    (sg : List ℤ → ℤ) {labels : LinComb} (d T : ℝ) (p : Fin 3) (hb : base ≤ 21)
    (hk : top p / 16 ^ 9 = base + p) (hν : ∀ j < 9, (dgt (top p) j : ℤ) - 6 = νL.getD j 0)
    (hq : ∀ p, (q p : ℕ) = p) (h1 : ∀ p : Fin 3, νL.getD p 0 = 1)
    (hl : labelsOk labels νL = true) : tgtVal d T (massTgt (q p) νL sg labels) (top p) =
      LabList.val prob d T (base + p) (shiftLabs sg 9 p 1 labels) := by
  have h := val_massTgt (d := d) (t := T) (sec_nine (base + p) (by omega)).symm hk hν (q p) sg hl
  rwa [hq, h1] at h

theorem tgtVal_A (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtA p) (topA p) =
    LabList.val prob d T (0 + p) (shiftLabs aLiftSign 9 p 1 aLabels) :=
  tgtVal_eq (top := topA) (q := fun p => f3aSplit9.g (Fin.castAdd 5 p))
    (νL := [1, 1, 1, 2, 2, 2, 2, 2, 0]) aLiftSign d T p (by norm_num) (topA_sec p)
    (by revert p; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tgtVal_B (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtB p) (topB p) =
    LabList.val prob d T (3 + p) (shiftLabs bLiftSign 9 p 1 bLabels) :=
  tgtVal_eq (top := topB) (q := fun p => f3bSplit9.g (Fin.castAdd 4 p)) (νL := bNuL)
    bLiftSign d T p (by norm_num) (topB_sec p) (by revert p; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem tgtVal_C (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtC p) (topC p) =
    LabList.val prob d T (6 + p) (shiftLabs cLiftSign 9 p 1 cLabels) :=
  tgtVal_eq (top := topC) (q := fun p => f3cSplit9.g (Fin.castAdd 5 p))
    (νL := [1, 1, 1, 2, 2, 2, 2, 2, 0]) cLiftSign d T p (by norm_num) (topC_sec p)
    (by revert p; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tgtVal_D (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtD p) (topD p) =
    LabList.val prob d T (9 + p) (shiftLabs dLiftSign 9 p 1 dLabels) :=
  tgtVal_eq (top := topD) (q := fun p => f3dSplit9.g (Fin.castAdd 5 p)) (νL := dNuL)
    dLiftSign d T p (by norm_num) (topD_sec p) (by revert p; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem tgtVal_G (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtG p) (topG p) =
    LabList.val prob d T (12 + p) (shiftLabs fgLiftSign 9 p 1 fgLabels) :=
  tgtVal_eq (top := topG) (q := fun p => f3gSplit9.g (Fin.castAdd 4 p)) (νL := fgNuL)
    fgLiftSign d T p (by norm_num) (topG_sec p) (by revert p; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem tgtVal_H (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtH p) (topH p) =
    LabList.val prob d T (15 + p) (shiftLabs fhLiftSign 9 p 1 fhLabels) :=
  tgtVal_eq (top := topH) (q := fun p => f3hSplit9.g (Fin.castAdd 3 p)) (νL := fhNuL)
    fhLiftSign d T p (by norm_num) (topH_sec p) (by revert p; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem tgtVal_I (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtI p) (topI p) =
    LabList.val prob d T (18 + p) (shiftLabs iLiftSign 9 p 1 iLabels) :=
  tgtVal_eq (top := topI) (q := fun p => f3iSplit9.g (Fin.castAdd 4 p)) (νL := iNuL)
    iLiftSign d T p (by norm_num) (topI_sec p) (by revert p; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem tgtVal_J (d T : ℝ) (p : Fin 3) : tgtVal d T (tgtJ p) (topJ p) =
    LabList.val prob d T (21 + p) (shiftLabs jLiftSign 9 p 1 f3jTarget) :=
  tgtVal_eq (top := topJ) (q := fun p => f3jSplit9.g (Fin.castAdd 3 p))
    (νL := [1, 1, 1, 3, 3, 2, 0, 0, 0]) jLiftSign d T p (by norm_num) (topJ_sec p)
    (by revert p; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The bare densities are combinations of labels.** -/
theorem bareVal_eq (d T : ℝ) : ∀ (f : Fin 10) (p : Fin 3),
    bareVal d T f p = LabList.val prob d T (bareSec f + p) (bareLabs f p)
  | 0, p => tgtVal_A d T p
  | 1, p => tgtVal_B d T p
  | 2, p => tgtVal_C d T p
  | 3, p => tgtVal_D d T p
  | 4, p => tgtVal_B d T p
  | 5, p => tgtVal_D d T p
  | 6, p => tgtVal_G d T p
  | 7, p => tgtVal_H d T p
  | 8, p => tgtVal_I d T p
  | 9, p => tgtVal_J d T p

/-! ### The list -/

/-- The labels of the ten bare densities, with each photon massive in turn. -/
noncomputable def bareComb : Comb :=
  (List.finRange 10).flatMap fun f : Fin 10 => (List.finRange 3).flatMap fun p : Fin 3 =>
    LabList.comb 1 (bareSec f + p) (bareLabs f p)

/-- The labels of the counterterms, with each photon massive in turn. -/
noncomputable def ctComb : Comb :=
  ctLabs.flatMap fun u => u.2.flatMap fun v => LabList.comb (u.1 / 64) v.1 v.2

/-- **The labels of the vertex with one massive photon**, with their coefficients. -/
noncomputable def vertexComb : Comb := bareComb ++ ctComb

/-! ### The range of the powers -/

theorem range_bareLabs (f : Fin 10) (p : Fin 3) : ∀ u ∈ bareLabs f p, InRange u.2 := by
  have h (sg : List ℤ → ℤ) {labels : LinComb} (hl : rangeOk 9 labels = true) :
      ∀ u ∈ shiftLabs sg 9 p 1 labels, InRange u.2 := range_shiftLabs hl (by norm_num)
  have a := h aLiftSign (labels := aLabels) (by decide +kernel)
  have b := h bLiftSign (labels := bLabels) (by decide +kernel)
  have c := h cLiftSign (labels := cLabels) (by decide +kernel)
  have e := h dLiftSign (labels := dLabels) (by decide +kernel)
  have g := h fgLiftSign (labels := fgLabels) (by decide +kernel)
  have k := h fhLiftSign (labels := fhLabels) (by decide +kernel)
  have i := h iLiftSign (labels := iLabels) (by decide +kernel)
  have j := h jLiftSign (labels := f3jTarget) (by decide +kernel)
  match f with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact e
  | 4 => exact b
  | 5 => exact e
  | 6 => exact g
  | 7 => exact k
  | 8 => exact i
  | 9 => exact j

/-- The labels of a list belong to sectors with nine variables, and their powers are in range. -/
def SecLabs.Ok (l : SecLabs) : Prop := ∀ v ∈ l, v.1 < 31 ∧ ∀ u ∈ v.2, InRange u.2

theorem ok_oneTwo {X A B : LinComb} (hX : rangeOk 2 X = true) (hA : rangeOk 5 A = true)
    (hB : rangeOk 5 B = true) : SecLabs.Ok (oneTwo X A B) := by
  have h (l₁ l₂ : LabList) (h₁ : ∀ u ∈ l₁, u.2.length = 2 ∧ ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9)
      (h₂ : ∀ u ∈ l₂, u.2.length = 5 ∧ ∀ x ∈ u.2, -6 ≤ x ∧ x ≤ 9) :
      ∀ u ∈ prodLabs pat25 l₁ l₂, InRange u.2 :=
    range_prodLabs (fun u hu => (h₁ u hu).2) fun u hu => (h₂ u hu).2
  have xP : ∀ u ∈ oneP X, _ := range_plainLabs hX
  have xM : ∀ u ∈ oneM X, _ := range_shiftLabs hX (by norm_num)
  have aP : ∀ u ∈ twoP A, _ := range_plainLabs hA
  have bP : ∀ u ∈ twoP B, _ := range_plainLabs hB
  have aM (q) : ∀ u ∈ twoM q A, _ := range_shiftLabs hA (by norm_num)
  have bM (q) : ∀ u ∈ twoM q B, _ := range_shiftLabs hB (by norm_num)
  simp only [SecLabs.Ok, oneTwo, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨⟨by norm_num, h _ _ xM aP⟩, ⟨by norm_num, h _ _ xM bP⟩, ⟨by norm_num, h _ _ xP (aM 0)⟩,
    ⟨by norm_num, h _ _ xP (bM 0)⟩, ⟨by norm_num, h _ _ xP (aM 1)⟩, ⟨by norm_num, h _ _ xP (bM 1)⟩⟩

theorem ok_oneOneOne {X Y Z : LinComb} (hX : rangeOk 2 X = true) (hY : rangeOk 2 Y = true)
    (hZ : rangeOk 2 Z = true) : SecLabs.Ok (oneOneOne X Y Z) := by
  have h {X Y Z : LinComb} (hX : rangeOk 2 X = true) (hY : rangeOk 2 Y = true)
      (hZ : rangeOk 2 Z = true) :
      ∀ u ∈ prodLabs pat24 (oneM X) (prodLabs pat11 (oneP Y) (oneP Z)), InRange u.2 :=
    range_prodLabs (fun u hu => (range_shiftLabs hX (by norm_num) u hu).2) fun u hu =>
      (range_prodLabs (fun u hu => (range_plainLabs hY u hu).2)
        (fun u hu => (range_plainLabs hZ u hu).2) u hu).2
  simp only [SecLabs.Ok, oneOneOne, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨⟨by norm_num, h hX hY hZ⟩, ⟨by norm_num, h hY hX hZ⟩, ⟨by norm_num, h hZ hX hY⟩⟩

theorem ok_ctLabs : ∀ u ∈ ctLabs, SecLabs.Ok u.2 := by
  simp only [ctLabs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨ok_oneTwo ?_ ?_ ?_, ok_oneTwo ?_ ?_ ?_, ok_oneTwo ?_ ?_ ?_, ok_oneTwo ?_ ?_ ?_,
    ok_oneOneOne ?_ ?_ ?_, ok_oneOneOne ?_ ?_ ?_, ok_oneOneOne ?_ ?_ ?_, ok_oneOneOne ?_ ?_ ?_,
    ok_oneOneOne ?_ ?_ ?_⟩ <;> decide +kernel

/-! ### The value of the list -/

theorem re_sum {ι : Type*} (l : List ι) (f : ι → ℂ) :
    (l.map f).sum.re = (l.map fun i => (f i).re).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.sum_cons, Complex.add_re, ih, List.map_cons,
      List.sum_cons]

theorem val_bareComb (d T : ℝ) :
    bareComb.val prob d T = (∑ f, ∑ p, bareVal d T f p).re := by
  have h (f : Fin 10) (p : Fin 3) : (LabList.comb 1 (bareSec f + p) (bareLabs f p)).val prob d T =
      (bareVal d T f p).re := by
    rw [comb_val 1 (sec_nine _ (by revert p f; decide)) (range_bareLabs f p), one_mul, bareVal_eq]
  simp only [bareComb, Comb.val_flatMap, h, Fin.sum_univ_def, re_sum]

theorem val_ctComb (d T : ℝ) : ctComb.val prob d T = (ctVal d T).re := by
  have h1 : ((1 / 64 : ℝ) : ℂ) = 1 / 64 := by push_cast; rfl
  rw [ctComb, Comb.val_flatMap, ctVal, ← h1, Complex.re_ofReal_mul, re_sum, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  have h2 : ((u.1 : ℤ) : ℂ) = ((u.1 : ℝ) : ℂ) := by push_cast; rfl
  rw [Comb.val_flatMap, h2, Complex.re_ofReal_mul, SecLabs.val, re_sum, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
  obtain ⟨h3, h4⟩ := ok_ctLabs u hu v hv
  rw [comb_val _ (sec_nine _ h3) h4]
  ring

theorem setEConst_real (d : ℝ) : setEConst d = (vertexNorm d : ℂ) := by
  have h : setEConst d =
      (((4 * Real.pi) ^ (3 * (2 - d / 2)) / (512 * (d - 1) * (d - 2)) : ℝ) : ℂ) := by
    rw [setEConst, Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [vertexNorm, h, Complex.ofReal_re]

/-- **The density of the vertex with each photon massive in turn** has a value, for all positive
dimensions that are not rational. Its real part is the value of the list `vertexComb`. -/
theorem hasVal_vertex {d T : ℝ} (h0 : 0 < d) (hd : Irr d) (hT : 0 < T) :
    ∃ v, HasVal (fun a => (massSum T a : ℂ) * crossB ctDens d a) v ∧
      v.re = vertexComb.val prob d T := by
  refine ⟨_, hasVal_crossB (fun s a => ?_) (hasVal_bare_sum h0 hd hT)
    (hasVal_ctDens_mass hd h0 hT), ?_⟩
  · exact congrArg Complex.ofReal (Equiv.sum_comp s fun i => Real.exp (-(T * a i)))
  · rw [vertexComb, Comb.val_append, val_bareComb, val_ctComb, Complex.add_re]

/-- **The vertex with one massive photon as a combination of labels.** -/
theorem labelled : Labelled prob vertexComb := by
  filter_upwards [integrableOn_massSum_dim, toFour_dims] with d h1 h2 T hT
  have hd : Irr d := fun q hq => h2.2.2 ⟨q, by exact_mod_cast hq.symm⟩
  obtain ⟨v, hv, e⟩ := hasVal_vertex (by linarith [h2.1]) hd hT
  rw [massiveAt, (HasVal.of_integrableOn (h1 T hT.le)).unique hv, setEConst_real,
    Complex.re_ofReal_mul, e]

end QED.FourLoop.SetThree.Num

end
