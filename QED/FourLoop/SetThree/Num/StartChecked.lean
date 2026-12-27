/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.FourLoop.SetThree.Num.StartSectors
public import QED.FourLoop.SetThree.Num.StartUnit

/-!
# Checked tables of a sector

`CheckedOn P k τ U`: the finite checks of the table `τ` for the sector `k` hold with the rows `U`,
some direction and some certificate of completeness. Then every label of the sector has a value
(`CheckedOn.fine`), and the value at unit powers is the unit value of the polynomial of the table
(`CheckedOn.unit`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- **The finite checks of the table `τ` hold** with the rows `U`. -/
def CheckedOn (P : Prob) (k : ℕ) (τ : Tab) (U : List (List ℤ)) : Prop :=
  ∃ (w : List ℕ) (h : ℕ) (C : List (List ℤ × List (List ℤ))) (D : ℤ)
    (A : List (List ℤ)), (P.sec k).ok P.L D A = true ∧
      FacetFamily.Ok (P.sec k).N (τ.polyU ++ τ.polyΦ) U (wOf _ w) h (P.L + 1) C ∧
      (τ.polyU ≠ [] ∧ (∀ t ∈ τ.polyU, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L) ∧
        (∀ t ∈ τ.polyΦ, ∑ i : Fin (P.sec k).N, t.1.getD i 0 = P.L + 1) ∧
        rowOf (P.sec k).N
          (fun j => bif Nat.beq j (P.sec k).N then ((P.L + 1 : ℕ) : ℤ) else -1) ∈ U) ∧
      τ.ok P k = true

/-- All coefficients of a table, if they do not depend on the parameter. -/
def tabPoly (τ : Tab) : ZPoly := τ.U ++ τ.Φ.map fun p => (p.1, p.2.1)

variable {P : Prob} {k : ℕ} {τ : Tab} {U : List (List ℤ)} {d t : ℝ}

/-- **Every label of the sector has a value.** -/
theorem CheckedOn.fine (H : CheckedOn P k τ U) (hd : Irr d) (ht : 0 < t) : P.Fine d t k := by
  obtain ⟨w, h, C, D, A, h₀, h₁, h₂, h₃⟩ := H
  exact Prob.fine_of_check h₀ h₁ h₂ h₃ hd ht

/-- The families for all positive values of the parameter. -/
theorem CheckedOn.famsOn (H : CheckedOn P k τ U) :
    P.FamsOn k ((τ.polyU ++ τ.polyΦ).map Prod.fst) U := by
  obtain ⟨w, h, C, D, A, h₀, h₁, h₂, h₃⟩ := H
  exact Prob.famsOn_of_check h₀ h₁ h₂ h₃

theorem wEval_coeff (h : τ.ok P k = true) (hb : ∀ p ∈ τ.Φ, p.2.2 = 0) {N : ℕ} (x : Fin N → ℝ) :
    wEval (τ.coeff t) (τ.polyU ++ τ.polyΦ) x = ZPoly.eval (tabPoly τ) x := by
  simp only [wEval, tabPoly, ZPoly.eval, List.map_append, List.sum_append, Tab.polyU, Tab.polyΦ,
    List.map_map]
  congr 1 <;> refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  · have h1 := Tab.coeff_eq (t := t) h (p := (p.1, p.2, 0))
      (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    simp only [Function.comp_apply]
    rw [h1]
    simp
  · have h1 := Tab.coeff_eq (t := t) h (p := p) (List.mem_append_right _ hp)
    simp only [Function.comp_apply]
    rw [h1, hb p hp]
    simp

/-- **The value at unit powers**, for three loop momenta and a sector without numerators, is the
unit value of the polynomial of the table. -/
theorem CheckedOn.unit (H : CheckedOn P k τ U) (hL : P.L = 3) (hb : ∀ p ∈ τ.Φ, p.2.2 = 0)
    {F : (Fin (P.sec k).N → ℝ) → ℝ} (hF : ∀ x, ZPoly.eval (tabPoly τ) x = F x)
    (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) {n : Fin ((P.sec k).N + (P.sec k).M) → ℤ}
    (hn : ∀ i, n ((P.sec k).lines i) = 1) (hn' : ∀ b ∉ Set.range (P.sec k).lines, n b = 0)
    (m : List ℤ) {ε : ℂ} (hε : 4 - 2 * ε = d) :
    F3cIsUnitValue F (fun _ _ => (-1) ^ m.sum * P.val d t k n) m ε := by
  obtain ⟨w, h, C, D, A, h₀, h₁, h₂, h₃⟩ := H
  have hl := Sec.lines_of_check (s := P.sq t) h₀ ht.le
  simp only [Sec.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h₀
  have key (L : ℕ) (hL : L = 3) (E : GaussForm L ((P.sec k).N + (P.sec k).M))
      (B : E.Family (P.sec k).lines (P.sq t)) (hl : E.Lines (P.sec k).lines (P.sq t))
      (hB : ∀ x, B.W.g x = F x) :
      F3cIsUnitValue F (fun _ _ => (-1) ^ m.sum * E.val (P.sec k).lines d (P.sq t) n) m ε := by
    subst hL
    exact B.isUnitValue hl hd h0 hB hn hn' m hε
  exact key P.L hL _ (Sec.family h₁ h₂ h₃ hl h₀.1 ht) hl fun x =>
    (wEval_coeff (t := t) h₃ hb x).trans (hF x)

end QED.FourLoop.SetThree.Num

end
