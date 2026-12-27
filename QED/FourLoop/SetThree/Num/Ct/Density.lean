/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Ct.Split
public import QED.FourLoop.SetThree.Num.Ct.Values

/-!
# The counterterm density with each photon massive in turn

`hasVal_ctDens_mass`: the density `ctDens d` of the counterterms of set (e), times the sum of
`exp (-T a_p)` over the three photons `p`, has a value, which is the combination `ctLabs` of labels
of the sectors 24 to 30 of `prob`, divided by `64`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### Labels of several sectors -/

/-- Combinations of labels of `prob`, each with the number of its sector. -/
abbrev SecLabs := List (ℕ × LabList)

/-- The value of combinations of labels of several sectors. -/
noncomputable def SecLabs.val (d t : ℝ) (l : SecLabs) : ℂ :=
  (l.map fun u => LabList.val prob d t u.1 u.2).sum

/-- The labels of a table of `f1a` with a massless photon. -/
def oneP (X : LinComb) : LabList := plainLabs sg1 X

/-- The labels of a table of `f1a` with a massive photon. -/
def oneM (X : LinComb) : LabList := shiftLabs sg1 2 0 1 X

/-- The labels of a table of a two-loop family with massless photons. -/
def twoP (A : LinComb) : LabList := plainLabs sg2 A

/-- The labels of a table of a two-loop family with the massive photon `q`. -/
def twoM (q : ℕ) (A : LinComb) : LabList := shiftLabs sg2 5 q 1 A

/-- The product of a one-loop factor with the tables `A` of `f2a` and `B` of `f2b`, with each photon
massive in turn. -/
def oneTwo (X A B : LinComb) : SecLabs :=
  [(25, prodLabs pat25 (oneM X) (twoP A)), (28, prodLabs pat25 (oneM X) (twoP B)),
    (26, prodLabs pat25 (oneP X) (twoM 0 A)), (29, prodLabs pat25 (oneP X) (twoM 0 B)),
    (27, prodLabs pat25 (oneP X) (twoM 1 A)), (30, prodLabs pat25 (oneP X) (twoM 1 B))]

/-- The product of three one-loop factors, with each photon massive in turn. -/
def oneOneOne (X Y Z : LinComb) : SecLabs :=
  [(24, prodLabs pat24 (oneM X) (prodLabs pat11 (oneP Y) (oneP Z))),
    (24, prodLabs pat24 (oneM Y) (prodLabs pat11 (oneP X) (oneP Z))),
    (24, prodLabs pat24 (oneM Z) (prodLabs pat11 (oneP X) (oneP Y)))]

/-- **The counterterms**: the nine products of `ctDens`, times `64`. -/
noncomputable def ctLabs : List (ℤ × SecLabs) :=
  [(-32, oneTwo (f1aS0Target ++ ctF1aS0Rem) (f2aV1pTarget ++ ctF2aV1pRem)
      (f2bV1pTarget ++ ctF2bV1pRem)),
    (-8, oneTwo (f1aV0tTarget ++ ctF1aV0tRem) (f2aV0pTarget ++ ctF2aV0pRem)
      (f2bV0pTarget ++ ctF2bV0pRem)),
    (-8, oneTwo (f1aV0pTarget ++ ctF1aV0pRem) (f2aV0tTarget ++ ctF2aV0tRem)
      (f2bV0tTarget ++ F2bBare.v0tCompletion)),
    (-32, oneTwo f1aV1pTarget (f2aS0Target ++ ctF2aS0Rem) (f2bS0Target ++ F2bBare.s0Completion)),
    (16, oneOneOne (f1aS0Target ++ ctF1aS0Rem) f1aS1Target f1aV1pTarget),
    (16, oneOneOne (f1aS0Target ++ ctF1aS0Rem) (f1aS0Target ++ ctF1aS0Rem) f1aV2pTarget),
    (4, oneOneOne (f1aV0tTarget ++ ctF1aV0tRem) (f1aS0Target ++ ctF1aS0Rem) f1aV1pTarget),
    (1, oneOneOne (f1aV0tTarget ++ ctF1aV0tRem) (f1aV0tTarget ++ ctF1aV0tRem)
      (f1aV0pTarget ++ ctF1aV0pRem)),
    (4, oneOneOne (f1aS0Target ++ ctF1aS0Rem) f1aV1tTarget (f1aV0pTarget ++ ctF1aV0pRem))]

/-- The value of the counterterms with each photon massive in turn. -/
noncomputable def ctVal (d t : ℝ) : ℂ :=
  1 / 64 * (ctLabs.map fun u => (u.1 : ℂ) * SecLabs.val d t u.2).sum

/-! ### The numerators -/

theorem offOk_twoP {S : Sec} {m m' : ℕ} {B : LinComb} (hN : S.N = 4) (hM : S.M = 1)
    (h : okB m m' B = true) : offOk S (twoP B) = true := by
  have h1 := le_of_padOk h 4
  simp only [offOk, List.all_eq_true, List.mem_range, decide_eq_true_eq, twoP, plainLabs,
    List.mem_map]
  rintro _ ⟨u, hu, rfl⟩ k hk hk'
  obtain rfl : k = 4 := by omega
  exact h1 u hu

theorem offOk_twoM {S : Sec} {m m' q : ℕ} {B : LinComb} (hq : q < 4) (hN : S.N = 4) (hM : S.M = 1)
    (h : okB m m' B = true) : offOk S (twoM q B) = true := by
  have h1 := le_of_padOk h 4
  simp only [offOk, List.all_eq_true, List.mem_range, decide_eq_true_eq, twoM, shiftLabs,
    List.mem_flatMap, List.mem_map]
  rintro _ ⟨u, hu, j, -, rfl⟩ k hk hk'
  obtain rfl : k = 4 := by omega
  have h2 : ((List.range 5).map fun b => if b = q then 1 - (j : ℤ) else u.1.getD b 0).getD 4 0 =
      u.1.getD 4 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by norm_num)]
    change (if 4 = q then 1 - (j : ℤ) else u.1.getD 4 0) = _
    rw [ite_eq_right (by omega)]
  exact h2.trans_le (h1 u hu)

/-! ### Products of densities -/

section Split

variable {X : ℝ → ℂ} {W : ℝ → ℝ → ℂ} {T : ℝ} {x x' w w₀ w₁ : ℂ}

private theorem mass_one_two (hX : HasVal (fun a : Fin 1 → ℝ => X (a 0)) x)
    (hX' : HasVal (fun a : Fin 1 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * X (a 0)) x')
    (hW : HasVal (fun a : Fin 2 → ℝ => W (a 0) (a 1)) w)
    (hW₀ : HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * W (a 0) (a 1)) w₀)
    (hW₁ : HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 1)) : ℂ) * W (a 0) (a 1)) w₁) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) *
      (X (a 0) * W (a 1) (a 2))) (x' * w + x * w₀ + x * w₁) := by
  refine (((hX'.mul_split (finSumFinEquiv (m := 1) (n := 2)) hW).add
    (hX.mul_split (finSumFinEquiv (m := 1) (n := 2)) hW₀)).add
      (hX.mul_split (finSumFinEquiv (m := 1) (n := 2)) hW₁)).congr fun a _ => ?_
  change (Real.exp (-(T * a 0)) : ℂ) * X (a 0) * W (a 1) (a 2) +
    X (a 0) * ((Real.exp (-(T * a 1)) : ℂ) * W (a 1) (a 2)) +
      X (a 0) * ((Real.exp (-(T * a 2)) : ℂ) * W (a 1) (a 2)) = _
  rw [Fin.sum_univ_three]
  push_cast
  ring

private theorem mass_two_one (hX : HasVal (fun a : Fin 1 → ℝ => X (a 0)) x)
    (hX' : HasVal (fun a : Fin 1 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * X (a 0)) x')
    (hW : HasVal (fun a : Fin 2 → ℝ => W (a 0) (a 1)) w)
    (hW₀ : HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * W (a 0) (a 1)) w₀)
    (hW₁ : HasVal (fun a : Fin 2 → ℝ => (Real.exp (-(T * a 1)) : ℂ) * W (a 0) (a 1)) w₁) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) *
      (W (a 0) (a 1) * X (a 2))) (x' * w + x * w₀ + x * w₁) := by
  have h := ((hW.mul_split (finSumFinEquiv (m := 2) (n := 1)) hX').add
    (hW₀.mul_split (finSumFinEquiv (m := 2) (n := 1)) hX)).add
      (hW₁.mul_split (finSumFinEquiv (m := 2) (n := 1)) hX)
  rw [mul_comm x' w, mul_comm x w₀, mul_comm x w₁]
  refine h.congr fun a _ => ?_
  change W (a 0) (a 1) * ((Real.exp (-(T * a 2)) : ℂ) * X (a 2)) +
    (Real.exp (-(T * a 0)) : ℂ) * W (a 0) (a 1) * X (a 2) +
      (Real.exp (-(T * a 1)) : ℂ) * W (a 0) (a 1) * X (a 2) = _
  rw [Fin.sum_univ_three]
  push_cast
  ring

end Split

variable {d T : ℝ} (hd : Irr d) (h0 : 0 < d) (hT : 0 < T)
include hd h0 hT

omit h0 in
/-- The values that the products with a two-loop factor need. -/
theorem oneTwo_val {X A B : LinComb} {k k' : ℕ} (hB : okB k k' B = true) :
    LabList.val probOne d T 1 (oneM X) * (LabList.val probTwo d T 0 (twoP A) +
        LabList.val probTwo d T 3 (twoP B)) +
      LabList.val probOne d T 0 (oneP X) * (LabList.val probTwo d T 1 (twoM 0 A) +
        LabList.val probTwo d T 4 (twoM 0 B)) +
      LabList.val probOne d T 0 (oneP X) * (LabList.val probTwo d T 2 (twoM 1 A) +
        LabList.val probTwo d T 5 (twoM 1 B)) = SecLabs.val d T (oneTwo X A B) := by
  have e3 := offOk_twoP (S := probTwo.sec 3) rfl rfl hB
  have e4 := offOk_twoM (S := probTwo.sec 4) (q := 0) (by norm_num) rfl rfl hB
  have e5 := offOk_twoM (S := probTwo.sec 5) (q := 1) (by norm_num) rfl rfl hB
  simp only [mul_add, SecLabs.val, oneTwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    val_mul25 hd hT, val_mul26 hd hT, val_mul27 hd hT, val_mul28 hd hT e3, val_mul29 hd hT e4,
    val_mul30 hd hT e5]
  ring

/-- **A one-loop factor times a two-loop factor**, with each photon massive in turn. -/
theorem hasVal_oneTwo {X A B : LinComb} {m n k k' : ℕ} (hX : okOne m X = true)
    (hA : okA n A = true) (hB : okB k k' B = true) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) *
      (ctOne (m + 1 : ℕ) X d (a 0) * (ctTwoA (n + 1 : ℕ) A d (a 1) (a 2) +
        ctTwoB (k + 1 : ℕ) (k' + 1 : ℕ) B d (a 1) (a 2)))) (SecLabs.val d T (oneTwo X A B)) := by
  rw [← oneTwo_val hd hT hB]
  exact mass_one_two (W := fun x y => ctTwoA (n + 1 : ℕ) A d x y +
    ctTwoB (k + 1 : ℕ) (k' + 1 : ℕ) B d x y) (hasVal_one hd h0 hT hX) (hasVal_one_mass hd h0 hT hX)
    ((hasVal_A hd h0 hT hA).add (hasVal_B hd h0 hT hB))
    (((hasVal_A_mass0 hd h0 hT hA).add (hasVal_B_mass0 hd h0 hT hB)).congr fun _ _ =>
      (mul_add _ _ _).symm)
    (((hasVal_A_mass1 hd h0 hT hA).add (hasVal_B_mass1 hd h0 hT hB)).congr fun _ _ =>
      (mul_add _ _ _).symm)

/-- **A two-loop factor times a one-loop factor**, with each photon massive in turn. -/
theorem hasVal_twoOne {X A B : LinComb} {m n k k' : ℕ} (hX : okOne m X = true)
    (hA : okA n A = true) (hB : okB k k' B = true) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) *
      ((ctTwoA (n + 1 : ℕ) A d (a 0) (a 1) + ctTwoB (k + 1 : ℕ) (k' + 1 : ℕ) B d (a 0) (a 1)) *
        ctOne (m + 1 : ℕ) X d (a 2))) (SecLabs.val d T (oneTwo X A B)) := by
  rw [← oneTwo_val hd hT hB]
  exact mass_two_one (W := fun x y => ctTwoA (n + 1 : ℕ) A d x y +
    ctTwoB (k + 1 : ℕ) (k' + 1 : ℕ) B d x y) (hasVal_one hd h0 hT hX) (hasVal_one_mass hd h0 hT hX)
    ((hasVal_A hd h0 hT hA).add (hasVal_B hd h0 hT hB))
    (((hasVal_A_mass0 hd h0 hT hA).add (hasVal_B_mass0 hd h0 hT hB)).congr fun _ _ =>
      (mul_add _ _ _).symm)
    (((hasVal_A_mass1 hd h0 hT hA).add (hasVal_B_mass1 hd h0 hT hB)).congr fun _ _ =>
      (mul_add _ _ _).symm)

omit h0 in
/-- The values that the products of three one-loop factors need. -/
theorem oneOneOne_val {X Y Z : LinComb} :
    LabList.val probOne d T 1 (oneM X) *
        (LabList.val probOne d T 0 (oneP Y) * LabList.val probOne d T 0 (oneP Z)) +
      LabList.val probOne d T 1 (oneM Y) *
        (LabList.val probOne d T 0 (oneP X) * LabList.val probOne d T 0 (oneP Z)) +
      LabList.val probOne d T 1 (oneM Z) *
        (LabList.val probOne d T 0 (oneP X) * LabList.val probOne d T 0 (oneP Y)) =
          SecLabs.val d T (oneOneOne X Y Z) := by
  simp only [SecLabs.val, oneOneOne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ← val_mul24 hd hT, ← val_mul11 hd hT]
  ring

/-- **Three one-loop factors**, with each photon massive in turn. -/
theorem hasVal_oneOneOne {X Y Z : LinComb} {m n k : ℕ} (hX : okOne m X = true)
    (hY : okOne n Y = true) (hZ : okOne k Z = true) :
    HasVal (fun a : Fin 3 → ℝ => ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) *
      (ctOne (m + 1 : ℕ) X d (a 0) * (ctOne (n + 1 : ℕ) Y d (a 1) * ctOne (k + 1 : ℕ) Z d (a 2))))
      (SecLabs.val d T (oneOneOne X Y Z)) := by
  have y := hasVal_one hd h0 hT hY
  have y' := hasVal_one_mass hd h0 hT hY
  have z := hasVal_one hd h0 hT hZ
  have z' := hasVal_one_mass hd h0 hT hZ
  have h := mass_one_two (W := fun x y => ctOne (n + 1 : ℕ) Y d x * ctOne (k + 1 : ℕ) Z d y)
    (hasVal_one hd h0 hT hX) (hasVal_one_mass hd h0 hT hX)
    (y.mul_split (finSumFinEquiv (m := 1) (n := 1)) z)
    ((y'.mul_split (finSumFinEquiv (m := 1) (n := 1)) z).congr fun a _ => mul_assoc _ _ _)
    ((y.mul_split (finSumFinEquiv (m := 1) (n := 1)) z').congr fun a _ => mul_left_comm _ _ _)
  refine (congrArg (HasVal _) ?_).mpr h
  rw [← oneOneOne_val hd hT]
  simp only [oneP, oneM]
  ring

/-- **The counterterm density with each photon massive in turn.** -/
theorem hasVal_ctDens_mass : HasVal (fun a : Fin 3 → ℝ =>
    ((∑ p, Real.exp (-(T * a p)) : ℝ) : ℂ) * ctDens d a) (ctVal d T) := by
  have f₁ : okOne 1 (f1aV0tTarget ++ ctF1aV0tRem) = true := by decide +kernel
  have s : okOne 0 (f1aS0Target ++ ctF1aS0Rem) = true := by decide +kernel
  have f₁' : okOne 2 f1aV1tTarget = true := by decide +kernel
  have s' : okOne 1 f1aS1Target = true := by decide +kernel
  have v0 : okOne 1 (f1aV0pTarget ++ ctF1aV0pRem) = true := by decide +kernel
  have v1 : okOne 2 f1aV1pTarget = true := by decide +kernel
  have v2 : okOne 3 f1aV2pTarget = true := by decide +kernel
  have h1 := (hasVal_oneTwo hd h0 hT s (n := 2) (A := f2aV1pTarget ++ ctF2aV1pRem)
    (by decide +kernel) (k := 3) (k' := 2) (B := f2bV1pTarget ++ ctF2bV1pRem)
    (by decide +kernel)).const_mul (-32)
  have h2 := (hasVal_oneTwo hd h0 hT f₁ (n := 1) (A := f2aV0pTarget ++ ctF2aV0pRem)
    (by decide +kernel) (k := 2) (k' := 1) (B := f2bV0pTarget ++ ctF2bV0pRem)
    (by decide +kernel)).const_mul (-8)
  have h3 := (hasVal_twoOne hd h0 hT v0 (n := 1) (A := f2aV0tTarget ++ ctF2aV0tRem)
    (by decide +kernel) (k := 2) (k' := 1) (B := f2bV0tTarget ++ F2bBare.v0tCompletion)
    (by decide +kernel)).const_mul (-8)
  have h4 := (hasVal_twoOne hd h0 hT v1 (n := 0) (A := f2aS0Target ++ ctF2aS0Rem)
    (by decide +kernel) (k := 1) (k' := 0) (B := f2bS0Target ++ F2bBare.s0Completion)
    (by decide +kernel)).const_mul (-32)
  have h5 := (hasVal_oneOneOne hd h0 hT s s' v1).const_mul 16
  have h6 := (hasVal_oneOneOne hd h0 hT s s v2).const_mul 16
  have h7 := (hasVal_oneOneOne hd h0 hT f₁ s v1).const_mul 4
  have h8 := (hasVal_oneOneOne hd h0 hT f₁ f₁ v0).const_mul 1
  have h9 := (hasVal_oneOneOne hd h0 hT s f₁' v0).const_mul 4
  have h := ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).const_mul
    (1 / 64)
  refine ((congrArg (HasVal _) ?_).mpr h).congr fun a _ => ?_
  · simp only [ctVal, ctLabs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring
  · simp only [ctDens, ctS₁, ctS₁', ctF₁, ctF₁', ctF₂, ctS₂, ctV0One, ctV1One, ctV2One, ctV0Two,
      ctV1Two]
    norm_num
    ring

end QED.FourLoop.SetThree.Num

end
