/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Cert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher orders of the common denominator of a certificate

A certificate has its common denominator `q` only up to some power of `d - 4`. This is enough for
the value of the label. But the coefficients of the integrals `cols` have poles which cancel only in
the sum, and for the check `certOk`, which looks at each integral separately, more orders of `q` can
be necessary. The terms `q'` of higher order can be added to `q`, because the label has a pole of
bounded order.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.FinStep

theorem eval_append (p q : Poly3) (x y z : ℝ) :
    Poly3.eval (p ++ q) x y z = p.eval x y z + q.eval x y z := by
  simp [Poly3.eval]

theorem low_append (n : ℕ) (p q : Poly3) : Poly3.low n (p ++ q) = p.low n ++ q.low n :=
  List.filter_append ..

theorem high_append (n : ℕ) (p q : Poly3) : Poly3.high n (p ++ q) = p.high n ++ q.high n := by
  simp [Poly3.high]

theorem low_mono {p : Poly3} {m n : ℕ} (h : p.low n = []) (hm : m ≤ n) : p.low m = [] := by
  rw [Poly3.low, List.filter_eq_nil_iff] at h ⊢
  intro u hu h1
  exact h u hu (by simpa using (of_decide_eq_true h1).trans_le hm)

/-- A polynomial without terms below the power `n` of `d - 4` is zero at `d = 4` after division by a
smaller power. -/
theorem high_zero {p : Poly3} {m n : ℕ} (h : p.low n = []) (hm : m < n) (T : ℝ) :
    (p.high m).eval T 0 1 = 0 := by
  rw [Poly3.eval]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  rw [Poly3.high, List.mem_map] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  have h1 := (List.filter_eq_nil_iff.1 h) u' (List.mem_filter.1 hu').1
  have h2 : u'.2.1 - m ≠ 0 := by
    have : ¬ u'.2.1 < n := by simpa using h1
    omega
  simp [h2]

theorem bigO_poly (p : Poly3) {n : ℕ} (h : p.low n = []) :
    BigO badSet (n : ℤ) fun d T => p.eval T (d - 4) 1 :=
  (regOn_pv badSet (listOf (p.high n))).bigO_zpow (Near.of_forall fun d _ T _ => by
    rw [p.eval_split n T (d - 4) 1, h, pv_listOf, zpow_natCast]
    simp [Poly3.eval])

/-- **Higher orders of the denominator.** If `f` has a pole of order at most `p`, terms of the order
`w + v + p` in `d - 4` can be added to the denominator `q`, which has a zero of the order `v`. -/
theorem bigO_den {B : Box} {q q' : Poly3} {v p w : ℕ} {s : ℤ} {k : ℕ} {ms : List (List ℤ × ℕ)}
    {f : ℝ → ℝ → ℝ} (hf : BigO badSet w fun d T => f d T - (rightComb B q s k ms).val prob d T)
    (hp : BigO badSet (-(p : ℤ)) f) (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (w + v + p) = []) (hwp : 0 < w + p) :
    (BigO badSet w fun d T => f d T - (rightComb B (q ++ q') s k ms).val prob d T) ∧
      Poly3.low v (q ++ q') = [] ∧
      ∀ T : ℝ, 0 < T → T ∉ badSet → (Poly3.high v (q ++ q')).eval T 0 1 ≠ 0 := by
  have h1 : Poly3.low v (q ++ q') = [] := by
    rw [low_append, hq, low_mono hq' (by omega)]; rfl
  have h2 : ∀ T : ℝ, 0 < T → T ∉ badSet → (Poly3.high v (q ++ q')).eval T 0 1 ≠ 0 :=
    fun T h h' => by
      rw [high_append, eval_append, high_zero hq' (by omega), add_zero]
      exact h0 T h h'
  refine ⟨?_, h1, h2⟩
  obtain ⟨hne, -⟩ := near_eval hq h0
  obtain ⟨hne', hinv⟩ := near_eval h1 h2
  have h3 := ((bigO_poly q hq).mul hinv).mul hf
  have h4 := ((bigO_poly q' hq').mul hinv).mul hp
  refine ((h3.le (l := (w : ℤ)) (by omega)).add (h4.le (l := (w : ℤ)) (by push_cast; omega))).congr
    fun T₀ h h' => ?_
  filter_upwards [hne T₀ h h', hne' T₀ h h'] with y e1 e2
  have h5 : ∀ q : Poly3, (rightComb B q s k ms).val prob y.1 y.2 = (q.eval y.2 (y.1 - 4) 1)⁻¹ *
      (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 y.2 (y.1 - 4) 1 *
        labelVal prob y.1 y.2 (packLab k a.1)).sum := fun q => by
    rw [rightComb, Comb.val, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [h5, h5, eval_append]
  rw [eval_append] at e2
  field_simp
  ring

/-- **From a row to the integrals `cols`**, as `bigO_label`, with higher orders of the denominator. -/
theorem bigO_label_den {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ} {B : Box}
    {q q' : Poly3} {v p : ℕ} {c s : ℤ} {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B (q ++ q') v (c * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (w + v + p) = []) (hp : Poles prob [(κ, p)]) (hwp : 0 < w + p) :
    BigO badSet w fun d T => c * labelVal prob d T κ - colSum r d T := by
  obtain ⟨h1, h2, h3⟩ := bigO_den ((hf.superset hS).le hw)
    ((hp _ List.mem_cons_self).superset (Finset.empty_subset _)) hq
    (fun T h h' => h0 T h fun h'' => h' (hS h'')) hq' hwp
  exact bigO_label H h1 (Finset.Subset.refl _) le_rfl hL h2 h3

end QED.FourLoop.SetThree.Num.FinStep

end
