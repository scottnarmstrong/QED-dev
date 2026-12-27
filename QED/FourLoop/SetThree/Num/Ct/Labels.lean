/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.DimReg.GaussProd
public import QED.DimReg.GaussShift
public import QED.FourLoop.SetThree.Num.MassLabels

/-!
# Lists of labels with polynomial coefficients

`LabList.val P d t k l` is the combination `l` of labels of the sector `k`, with polynomials in the
dimension `d` and the squared mass `t` as coefficients.

* `shiftLabs`: the labels of a table with a massive photon. The operator of the denominator is
  `D + t`, so a numerator gives several labels;
* `plainLabs`: the labels of a table;
* `LabList.val_mul`: if the momenta of a sector fall into two independent groups, then the product
  of two combinations of the parts is a combination of labels of this sector, `prodLabs`.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.ThreeLoop QED.DimReg.DilVal
open QED.DimReg.F3cJet QED.Algebra.IBPCert

namespace QED.FourLoop.SetThree.Num

/-- A combination of labels: polynomials in the dimension and the squared mass, and the powers. -/
abbrev LabList := List (List (ℕ × ℕ × ℤ) × List ℤ)

/-- The value of a combination of labels of the sector `k`. -/
noncomputable def LabList.val (P : Prob) (d t : ℝ) (k : ℕ) (l : LabList) : ℂ :=
  (l.map fun u => evL u.1 (d : ℂ) (t : ℂ) * P.val d t k (toVec _ u.2)).sum

theorem LabList.val_nil (P : Prob) (d t : ℝ) (k : ℕ) : LabList.val P d t k [] = 0 := rfl

theorem LabList.val_cons (P : Prob) (d t : ℝ) (k : ℕ) (u) (l : LabList) :
    LabList.val P d t k (u :: l) =
      evL u.1 (d : ℂ) (t : ℂ) * P.val d t k (toVec _ u.2) + LabList.val P d t k l := rfl

theorem LabList.val_append (P : Prob) (d t : ℝ) (k : ℕ) (l l' : LabList) :
    LabList.val P d t k (l ++ l') = LabList.val P d t k l + LabList.val P d t k l' := by
  simp [LabList.val]

/-! ### The labels of a table -/

/-- The monomials of a polynomial in the dimension, times `c t ^ m`. -/
def polyDT (c : ℤ) (m : ℕ) : ℕ → Poly → List (ℕ × ℕ × ℤ)
  | _, [] => []
  | i, a :: l => (i, m, c * a) :: polyDT c m (i + 1) l

theorem evL_polyDT (c : ℤ) (m : ℕ) (x y : ℂ) : ∀ (l : Poly) (i : ℕ),
    evL (polyDT c m i l) x y = c * y ^ m * (x ^ i * Poly.eval x l)
  | [], i => by simp [polyDT]
  | a :: l, i => by
    rw [polyDT, evL_cons, evL_polyDT c m x y l (i + 1), Poly.eval_cons]
    push_cast
    ring

/-- The labels of a table, with the signs `sg`. -/
def plainLabs (sg : List ℤ → ℤ) (labels : LinComb) : LabList :=
  labels.map fun u => (polyDT (sg u.1) 0 0 u.2, u.1)

/-- **The labels of a table with a massive photon** in the variable `q`, whose power is lifted to
`ν`. -/
def shiftLabs (sg : List ℤ → ℤ) (K q : ℕ) (ν : ℤ) (labels : LinComb) : LabList :=
  labels.flatMap fun u => (List.range ((ν - u.1.getD q 0).toNat + 1)).map fun j =>
    (polyDT (sg u.1 * ((ν - u.1.getD q 0).toNat.choose j * (-1) ^ ((ν - u.1.getD q 0).toNat - j)))
        ((ν - u.1.getD q 0).toNat - j) 0 u.2,
      (List.range K).map fun b => if b = q then ν - j else u.1.getD b 0)

theorem val_plainLabs (P : Prob) (d t : ℝ) (k : ℕ) (sg : List ℤ → ℤ) (labels : LinComb) :
    LabList.val P d t k (plainLabs sg labels) = (labels.map fun u => Poly.eval (d : ℂ) u.2 *
      (sg u.1 : ℂ) * P.val d t k (toVec _ u.1)).sum := by
  rw [LabList.val, plainLabs, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply]
  rw [evL_polyDT]
  ring

private theorem sum_map_range (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The values of the labels of a table with a massive photon. -/
theorem val_shiftLabs (P : Prob) (d t : ℝ) (k : ℕ) (sg : List ℤ → ℤ)
    (q : Fin ((P.sec k).N + (P.sec k).M)) (νK : List ℤ) (labels : LinComb)
    (hl : ∀ u ∈ labels, u.1.getD q 0 ≤ νK.getD q 0) :
    LabList.val P d t k (shiftLabs sg ((P.sec k).N + (P.sec k).M) q (νK.getD q 0) labels) =
      (labels.map fun u => Poly.eval (d : ℂ) u.2 * (sg u.1 : ℂ) *
        ((P.sec k).form P.L t).shiftVal (P.sec k).lines d (P.sq t) t q (toVec _ u.1)
          fun b => (νK.getD b 0 - u.1.getD b 0).toNat).sum := by
  induction labels with
  | nil => rfl
  | cons u labels ih =>
    rw [shiftLabs, List.flatMap_cons, LabList.val_append, List.map_cons, List.sum_cons]
    refine congrArg₂ (· + ·) ?_ (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have h := hl u List.mem_cons_self
    rw [LabList.val, List.map_map, GaussForm.shiftVal, Finset.mul_sum, sum_map_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [evL_polyDT]
    have h1 : (toVec ((P.sec k).N + (P.sec k).M) ((List.range ((P.sec k).N + (P.sec k).M)).map
        fun b => if b = (q : ℕ) then νK.getD q 0 - (j : ℕ) else u.1.getD b 0)) =
        GaussForm.shiftLab (toVec _ u.1) (fun b => (νK.getD b 0 - u.1.getD b 0).toNat) q j := by
      funext b
      have h2 : (((List.range ((P.sec k).N + (P.sec k).M)).map fun b : ℕ =>
          if b = (q : ℕ) then νK.getD q 0 - (j : ℕ) else u.1.getD b 0).getD (b : ℕ) 0) =
            if (b : ℕ) = (q : ℕ) then νK.getD q 0 - (j : ℕ) else u.1.getD b 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range b.2]
        rfl
      rw [toVec, h2, GaussForm.shiftLab]
      by_cases hb : b = q
      · subst hb
        simp only [toVec, Function.update_self, ite_true]
        omega
      · rw [ite_eq_right fun e => hb (Fin.ext e), Function.update_of_ne hb, toVec]
    rw [h1, Prob.val]
    push_cast
    rw [neg_pow (t : ℂ)]
    ring

/-! ### Products -/

/-- The powers of two labels at the variables of the pattern: `(0, i)` is the variable `i` of the
first label, `(1, i)` the variable `i` of the second label, and other entries give the power `0`. -/
def glueLab (pat : List (ℕ × ℕ)) (u v : List ℤ) : List ℤ :=
  pat.map fun p => if p.1 = 0 then u.getD p.2 0 else if p.1 = 1 then v.getD p.2 0 else 0

/-- The products of two combinations of labels. -/
def prodLabs (pat : List (ℕ × ℕ)) (l₁ l₂ : LabList) : LabList :=
  l₁.flatMap fun u => l₂.map fun v => (mulL u.1 v.1, glueLab pat u.2 v.2)

/-- The powers of the numerators of a list of labels are not positive. -/
def offOk (S : Sec) (l : LabList) : Bool :=
  l.all fun u => (List.range (S.N + S.M)).all fun h => decide (S.N ≤ h → u.2.getD h 0 ≤ 0)

/-- **The momenta of the sector `S` fall into those of `S₁` and `S₂`**: finitely many equations
between integers. `a`, `b`, `c` are the numbers of the loop momenta, of the variables and of the
lines, and `pat` lists the variables of the parts for the variables of `S`. -/
abbrev SecSplit (S S₁ S₂ : Sec) {L L₁ L₂ : ℕ} (a : Fin L₁ ⊕ Fin L₂ ≃ Fin L)
    (b : Fin (S₁.N + S₁.M) ⊕ Fin (S₂.N + S₂.M) ↪ Fin (S.N + S.M))
    (c : Fin S₁.N ⊕ Fin S₂.N ≃ Fin S.N) (pat : List (ℕ × ℕ)) : Prop :=
  (∀ h, (S.var (b (.inl h))).a = (S₁.var h).a ∧ (S.var (b (.inl h))).b = (S₁.var h).b ∧
    (∀ i : Fin L₁, (∀ j : Fin L₁, (S.var (b (.inl h))).mat (a (.inl i)) (a (.inl j)) =
        (S₁.var h).mat i j) ∧
      (∀ j : Fin L₂, (S.var (b (.inl h))).mat (a (.inl i)) (a (.inr j)) = 0) ∧
      (S.var (b (.inl h))).mat (a (.inl i)) L = (S₁.var h).mat i L₁) ∧
    (S.var (b (.inl h))).mat L L = (S₁.var h).mat L₁ L₁ ∧
    ∀ (i : Fin L₂) (j : Fin (L + 1)), (S.var (b (.inl h))).mat (a (.inr i)) j = 0) ∧
  (∀ h, (S.var (b (.inr h))).a = (S₂.var h).a ∧ (S.var (b (.inr h))).b = (S₂.var h).b ∧
    (∀ i : Fin L₂, (∀ j : Fin L₂, (S.var (b (.inr h))).mat (a (.inr i)) (a (.inr j)) =
        (S₂.var h).mat i j) ∧
      (∀ j : Fin L₁, (S.var (b (.inr h))).mat (a (.inr i)) (a (.inl j)) = 0) ∧
      (S.var (b (.inr h))).mat (a (.inr i)) L = (S₂.var h).mat i L₂) ∧
    (S.var (b (.inr h))).mat L L = (S₂.var h).mat L₂ L₂ ∧
    ∀ (i : Fin L₁) (j : Fin (L + 1)), (S.var (b (.inr h))).mat (a (.inl i)) j = 0) ∧
  (∀ i : Fin S₁.N, (c (.inl i) : ℕ) = b (.inl (Fin.castAdd _ i))) ∧
  (∀ i : Fin S₂.N, (c (.inr i) : ℕ) = b (.inr (Fin.castAdd _ i))) ∧
  (∀ h, pat.getD (b (.inl h)) (2, 0) = (0, (h : ℕ))) ∧
  (∀ h, pat.getD (b (.inr h)) (2, 0) = (1, (h : ℕ))) ∧
  ∀ h, (∀ i, b i ≠ h) → 2 ≤ (pat.getD h (2, 0)).1

section Product

variable {P P₁ P₂ : Prob} {k k₁ k₂ : ℕ} {a : Fin P₁.L ⊕ Fin P₂.L ≃ Fin P.L}
  {b : Fin ((P₁.sec k₁).N + (P₁.sec k₁).M) ⊕ Fin ((P₂.sec k₂).N + (P₂.sec k₂).M) ↪
    Fin ((P.sec k).N + (P.sec k).M)}
  {c : Fin (P₁.sec k₁).N ⊕ Fin (P₂.sec k₂).N ≃ Fin (P.sec k).N} {pat : List (ℕ × ℕ)}

theorem SecSplit.splits (H : SecSplit (P.sec k) (P₁.sec k₁) (P₂.sec k₂) a b c pat) (t : ℝ) :
    ((P.sec k).form P.L t).Splits ((P₁.sec k₁).form P₁.L t) ((P₂.sec k₂).form P₂.L t) a b := by
  obtain ⟨h1, h2, -⟩ := H
  constructor <;> intros <;> simp only [Sec.form, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
  case massL h => rw [(h1 h).1, (h1 h).2.1]
  case massR h => rw [(h2 h).1, (h2 h).2.1]
  case loopL h i j => rw [((h1 h).2.2.1 i).1 j]
  case loopR h i j => rw [((h2 h).2.2.1 i).1 j]
  case lineL h i => rw [((h1 h).2.2.1 i).2.2]
  case lineR h i => rw [((h2 h).2.2.1 i).2.2]
  case lastL h => rw [(h1 h).2.2.2.1]
  case lastR h => rw [(h2 h).2.2.2.1]
  case rowL h i j => rw [(h1 h).2.2.2.2 i j]; simp
  case rowR h i j => rw [(h2 h).2.2.2.2 i j]; simp
  case colL h i j => rw [((h1 h).2.2.1 i).2.1 j]; simp
  case colR h i j => rw [((h2 h).2.2.1 i).2.1 j]; simp

theorem getD_glueLab (u v : List ℤ) (h : ℕ) : (glueLab pat u v).getD h 0 =
    if (pat.getD h (2, 0)).1 = 0 then u.getD (pat.getD h (2, 0)).2 0
      else if (pat.getD h (2, 0)).1 = 1 then v.getD (pat.getD h (2, 0)).2 0 else 0 := by
  rw [glueLab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases pat[h]? <;> simp

theorem off_of_offOk {S : Sec} {l : LabList} (h : offOk S l = true) {u} (hu : u ∈ l) :
    GaussForm.Off S.lines (toVec _ u.2) := by
  intro i hi
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h u hu) i (List.mem_range.2 i.2)
  refine of_decide_eq_true h1 (not_lt.1 fun hN => hi ⟨⟨i, hN⟩, ?_⟩)
  exact Fin.ext rfl

/-- **The product of two labels** of independent momenta. -/
theorem val_glueLab (H : SecSplit (P.sec k) (P₁.sec k₁) (P₂.sec k₂) a b c pat) {d t : ℝ}
    (h₀ : P.sq t = P₁.sq t) (h₀' : P.sq t = P₂.sq t) (F₁ : P₁.Fine d t k₁) (F₂ : P₂.Fine d t k₂)
    {u v : List ℤ} (hu : GaussForm.Off (P₁.sec k₁).lines (toVec _ u))
    (hv : GaussForm.Off (P₂.sec k₂).lines (toVec _ v)) :
    P.val d t k (toVec _ (glueLab pat u v)) =
      P₁.val d t k₁ (toVec _ u) * P₂.val d t k₂ (toVec _ v) := by
  have hS := H.splits t
  obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := H
  have hL (i) : (P.sec k).lines (c (.inl i)) = b (.inl ((P₁.sec k₁).lines i)) := Fin.ext (h1 i)
  have hR (i) : (P.sec k).lines (c (.inr i)) = b (.inr ((P₂.sec k₂).lines i)) := Fin.ext (h2 i)
  have e1 (h) : toVec _ (glueLab pat u v) (b (.inl h)) = toVec _ u h := by
    rw [toVec, getD_glueLab, h3 h]; rfl
  have e2 (h) : toVec _ (glueLab pat u v) (b (.inr h)) = toVec _ v h := by
    rw [toVec, getD_glueLab, h4 h]; rfl
  have e3 (h) (hh : h ∉ Set.range b) : toVec _ (glueLab pat u v) h = 0 := by
    have := h5 h fun i hi => hh ⟨i, hi⟩
    rw [toVec, getD_glueLab, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hn : GaussForm.Off (P.sec k).lines (toVec _ (glueLab pat u v)) := by
    intro h hh
    by_cases hb : h ∈ Set.range b
    · obtain ⟨h | h, rfl⟩ := hb
      · rw [e1]
        exact hu h fun ⟨i, hi⟩ => hh ⟨_, (hL i).trans (by rw [hi])⟩
      · rw [e2]
        exact hv h fun ⟨i, hi⟩ => hh ⟨_, (hR i).trans (by rw [hi])⟩
    · exact (e3 h hb).le
  have hl₂ := F₂.1
  have hv₂ := F₂.2
  have hl₁ := F₁.1
  have hv₁ := F₁.2
  rw [← h₀] at hl₁ hv₁
  rw [← h₀'] at hl₂ hv₂
  have h := hS.val_eq hL hR hl₁ hl₂ hv₁ hv₂ hn e3
  simp only [e1, e2] at h
  rw [Prob.val, h, Prob.val, Prob.val, ← h₀, ← h₀']

/-- **The product of two combinations of labels** of independent momenta. -/
theorem LabList.val_mul (H : SecSplit (P.sec k) (P₁.sec k₁) (P₂.sec k₂) a b c pat) {d t : ℝ}
    (h₀ : P.sq t = P₁.sq t) (h₀' : P.sq t = P₂.sq t) (F₁ : P₁.Fine d t k₁) (F₂ : P₂.Fine d t k₂)
    {l₁ l₂ : LabList} (hl₁ : offOk (P₁.sec k₁) l₁ = true) (hl₂ : offOk (P₂.sec k₂) l₂ = true) :
    LabList.val P₁ d t k₁ l₁ * LabList.val P₂ d t k₂ l₂ =
      LabList.val P d t k (prodLabs pat l₁ l₂) := by
  have h (l : LabList) (hl : ∀ u ∈ l, u ∈ l₁) :
      LabList.val P₁ d t k₁ l * LabList.val P₂ d t k₂ l₂ =
        LabList.val P d t k (prodLabs pat l l₂) := by
    induction l with
    | nil => simp [prodLabs, LabList.val_nil]
    | cons u l ih =>
      rw [prodLabs, List.flatMap_cons, LabList.val_append, LabList.val_cons, add_mul]
      refine congrArg₂ (· + ·) ?_ (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
      rw [LabList.val, LabList.val, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      simp only [Function.comp_apply]
      rw [evL_mulL, val_glueLab H h₀ h₀' F₁ F₂ (off_of_offOk hl₁ (hl u List.mem_cons_self))
        (off_of_offOk hl₂ hv)]
      ring
  exact h l₁ fun _ h => h

end Product

end QED.FourLoop.SetThree.Num

end
