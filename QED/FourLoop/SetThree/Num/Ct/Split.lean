/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Ct.Exist
public import QED.FourLoop.SetThree.Num.Ct.Labels
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The products of the factors of the counterterms as labels of `prob`

`val_mul11` to `val_mul30`: the product of a combination of labels of the one-loop family with a
combination of labels of `f2a`, of `f2b` or of the product of two one-loop families. The products
of three loops are labels of the sectors 24 to 30 of `prob`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-! ### The numbers of the momenta, the variables and the lines -/

/-- Two loop momenta, one from each factor. -/
def loops11 : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) fun _ => 1
  invFun := ![.inl 0, .inr 0]
  left_inv := by decide
  right_inv := by decide

/-- Three loop momenta, the first from the first factor. -/
def loops12 : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 0) ![1, 2]
  invFun := ![.inl 0, .inr 0, .inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The variables of the product of two one-loop families. -/
def vars11 : Fin 2 ⊕ Fin 2 ↪ Fin 4 := ⟨Sum.elim ![0, 2] ![1, 3], by decide⟩

/-- The lines of the product of two one-loop families. -/
def lines11 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 2] ![1, 3]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The variables of the product of three one-loop families. -/
def vars24 : Fin 2 ⊕ Fin 4 ↪ Fin 9 := ⟨Sum.elim ![0, 3] ![1, 2, 4, 5], by decide⟩

/-- The lines of the product of three one-loop families. -/
def lines24 : Fin 2 ⊕ Fin 4 ≃ Fin 6 where
  toFun := Sum.elim ![0, 3] ![1, 2, 4, 5]
  invFun := ![.inl 0, .inr 0, .inr 1, .inl 1, .inr 2, .inr 3]
  left_inv := by decide
  right_inv := by decide

/-- The variables of the product of `f1a` with `f2a` or `f2b`. -/
def vars25 : Fin 2 ⊕ Fin 5 ↪ Fin 9 := ⟨Sum.elim ![0, 3] ![1, 2, 4, 5, 6], by decide⟩

/-- The lines of the product of `f1a` and `f2a`. -/
def lines25 : Fin 2 ⊕ Fin 5 ≃ Fin 7 where
  toFun := Sum.elim ![0, 3] ![1, 2, 4, 5, 6]
  invFun := ![.inl 0, .inr 0, .inr 1, .inl 1, .inr 2, .inr 3, .inr 4]
  left_inv := by decide
  right_inv := by decide

/-- The variables of the product of two one-loop families by those of the factors. -/
def pat11 : List (ℕ × ℕ) := [(0, 0), (1, 0), (0, 1), (1, 1)]

/-- The variables of the product of three one-loop families by those of the factors. -/
def pat24 : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (1, 2), (1, 3), (2, 0), (2, 0), (2, 0)]

/-- The variables of the product of a one-loop and a two-loop family by those of the factors. -/
def pat25 : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 0)]

/-! ### The finite checks -/

theorem split11 : SecSplit (probTwo.sec 6) (probOne.sec 0) (probOne.sec 0) (L := probTwo.L)
    (L₁ := probOne.L) (L₂ := probOne.L) loops11 vars11 lines11 pat11 := by decide +kernel

theorem split24 : SecSplit (prob.sec 24) (probOne.sec 1) (probTwo.sec 6) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars24 lines24 pat24 := by decide +kernel

theorem split25 : SecSplit (prob.sec 25) (probOne.sec 1) (probTwo.sec 0) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines25 pat25 := by decide +kernel

theorem split26 : SecSplit (prob.sec 26) (probOne.sec 0) (probTwo.sec 1) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines25 pat25 := by decide +kernel

theorem split27 : SecSplit (prob.sec 27) (probOne.sec 0) (probTwo.sec 2) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines25 pat25 := by decide +kernel

theorem split28 : SecSplit (prob.sec 28) (probOne.sec 1) (probTwo.sec 3) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines24 pat25 := by decide +kernel

theorem split29 : SecSplit (prob.sec 29) (probOne.sec 0) (probTwo.sec 4) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines24 pat25 := by decide +kernel

theorem split30 : SecSplit (prob.sec 30) (probOne.sec 0) (probTwo.sec 5) (L := prob.L)
    (L₁ := probOne.L) (L₂ := probTwo.L) loops12 vars25 lines24 pat25 := by decide +kernel

/-! ### The values -/

theorem offOk_of_zero {S : Sec} (h : S.M = 0) (l : LabList) : offOk S l = true := by
  simp only [offOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intros
  omega

variable {d t : ℝ} {l₁ l₂ : LabList} (hd : Irr d) (ht : 0 < t)
include hd ht

/-- The product of two one-loop factors with massless photons. -/
theorem val_mul11 : LabList.val probOne d t 0 l₁ * LabList.val probOne d t 0 l₂ =
    LabList.val probTwo d t 6 (prodLabs pat11 l₁ l₂) :=
  LabList.val_mul split11 (by rw [probOne_sq, probTwo_sq]) (by rw [probOne_sq, probTwo_sq])
    (famsOne0.fine hd ht) (famsOne0.fine hd ht) (offOk_of_zero rfl _) (offOk_of_zero rfl _)

/-- The product of a massive one-loop factor with the product of two others. -/
theorem val_mul24 : LabList.val probOne d t 1 l₁ * LabList.val probTwo d t 6 l₂ =
    LabList.val prob d t 24 (prodLabs pat24 l₁ l₂) :=
  LabList.val_mul split24 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne1.fine hd ht) (famsTwo6.fine hd ht) (offOk_of_zero rfl _) (offOk_of_zero rfl _)

/-- The product of a massive one-loop factor with labels of `f2a`. -/
theorem val_mul25 : LabList.val probOne d t 1 l₁ * LabList.val probTwo d t 0 l₂ =
    LabList.val prob d t 25 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split25 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne1.fine hd ht) (famsTwo0.fine hd ht) (offOk_of_zero rfl _) (offOk_of_zero rfl _)

/-- The product of a one-loop factor with labels of `f2a` with the first photon massive. -/
theorem val_mul26 : LabList.val probOne d t 0 l₁ * LabList.val probTwo d t 1 l₂ =
    LabList.val prob d t 26 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split26 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne0.fine hd ht) (famsTwo1.fine hd ht) (offOk_of_zero rfl _) (offOk_of_zero rfl _)

/-- The product of a one-loop factor with labels of `f2a` with the second photon massive. -/
theorem val_mul27 : LabList.val probOne d t 0 l₁ * LabList.val probTwo d t 2 l₂ =
    LabList.val prob d t 27 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split27 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne0.fine hd ht) (famsTwo2.fine hd ht) (offOk_of_zero rfl _) (offOk_of_zero rfl _)

/-- The product of a massive one-loop factor with labels of `f2b`. -/
theorem val_mul28 (h : offOk (probTwo.sec 3) l₂ = true) :
    LabList.val probOne d t 1 l₁ * LabList.val probTwo d t 3 l₂ =
      LabList.val prob d t 28 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split28 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne1.fine hd ht) (famsTwo3.fine hd ht) (offOk_of_zero rfl _) h

/-- The product of a one-loop factor with labels of `f2b` with the first photon massive. -/
theorem val_mul29 (h : offOk (probTwo.sec 4) l₂ = true) :
    LabList.val probOne d t 0 l₁ * LabList.val probTwo d t 4 l₂ =
      LabList.val prob d t 29 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split29 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne0.fine hd ht) (famsTwo4.fine hd ht) (offOk_of_zero rfl _) h

/-- The product of a one-loop factor with labels of `f2b` with the second photon massive. -/
theorem val_mul30 (h : offOk (probTwo.sec 5) l₂ = true) :
    LabList.val probOne d t 0 l₁ * LabList.val probTwo d t 5 l₂ =
      LabList.val prob d t 30 (prodLabs pat25 l₁ l₂) :=
  LabList.val_mul split30 (by rw [probOne_sq, prob_sq]) (by rw [prob_sq, probTwo_sq])
    (famsOne0.fine hd ht) (famsTwo5.fine hd ht) (offOk_of_zero rfl _) h

end QED.FourLoop.SetThree.Num

end
