/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.CertDen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher orders of the coefficients of a certificate

A certificate has the coefficients of its masters only up to some power of `d - 4`. This is enough
for the value of the label. But the reduction of a master to the integrals `cols` can have
coefficients with poles of higher order than the master itself, which cancel only in the sum. Then
the check needs more orders of the coefficient of this master. The missing terms can be added,
because the master has a pole of bounded order.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num.FinStep

/-- Adds the products of the polynomials of the list `ex` and the reductions of their labels in the
table `tab`. -/
noncomputable def sumX (tab : List (ℕ × ℕ × PRow)) (X Y M N : ℕ) (F : List Po) (K : ℕ)
    (E : List ℕ) (ex : List (ℕ × Poly3)) : List Po → (List Po → Bool) → Bool :=
  List.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun a _ ih u c => findK a.1 (fun _ r => loadK X Y M N (listOf a.2) fun p =>
      addR X Y M N F K E p r u fun u => ih u c) tab) ex

/-- **The check** `certOk` with additional terms: the list `ex` contains labels and the polynomials
in `T` and `d - 4` which are added to their coefficients. -/
noncomputable def certOkX (tab : List (ℕ × ℕ × PRow)) (W D J K : ℕ) (E : List ℕ) (B : Box)
    (q : Poly3) (v : ℕ) (s : ℤ) (k : ℕ) (ms : List (List ℤ × ℕ)) (ex : List (ℕ × Poly3)) (w : ℕ)
    (r : PRow) : Bool :=
  (B.ok && Nat.beq B.F 1 && K != 0 && ords.all fun p => decide (p + (w + v) + E.headD 0 ≤ J)) &&
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) facs fun F =>
  sumC tab X Y M N S D J F K E B s k (Nat.add w v) ms [] fun u =>
  sumX tab X Y M N F K E ex u fun u =>
  loadK X Y M N (listOf q) fun p => negK N p fun p => addR X Y M N F K E p r u fun u =>
  testK S D (Nat.pred X) (ords.map fun p => p + (w + v) + E.headD 0) u

variable {W D J : ℕ} {F : List (List (List ℤ))} {Fq : List Po} {K : ℕ} {E : List ℕ}
  {tab : List (ℕ × ℕ × PRow)}

theorem sumX_ok (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) :
    ∀ (ex : List (ℕ × Poly3)) {u : List Po} {h : ℕ → ℝ → ℝ → ℝ}, RowRp W D J u h → ∀ c,
      sumX tab (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq K E ex u c =
        true →
      (∀ a ∈ ex, (a.1, look a.1 tab) ∈ tab ∧ rowOk K E (look a.1 tab).2 = true) ∧
        ∃ v, c v = true ∧ RowRp W D J v fun b t x => h b t x +
          (ex.map fun a => a.2.eval x t 1 * cofR F K E (look a.1 tab).2 b t x).sum
  | [], u, h, hu, c, H => ⟨by simp, u, H, fun b => (hu b).of_eq fun t s => by simp⟩
  | a :: ex, u, h, hu, c, H => by
    have H' : findK a.1 (fun _ r => loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
      (2 ^ (W * D * J) - 1) (listOf a.2) fun p => addR (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J))
        (2 ^ (W * D * J) - 1) Fq K E p r u fun u => sumX tab (2 ^ W + 1) (2 ^ (W * D))
          (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq K E ex u c) tab = true := H
    obtain ⟨h1, H'⟩ := findK_ok H'
    obtain ⟨p, H', h2⟩ := loadK_ok _ _ H'
    obtain ⟨h3, v, H', h4⟩ := addR_ok hF h2 _ hu _ H'
    obtain ⟨h5, v', H', h6⟩ := sumX_ok hF ex h4 _ H'
    refine ⟨List.forall_mem_cons.2 ⟨⟨h1, h3⟩, h5⟩, v', H', fun b => (h6 b).of_eq fun t s => ?_⟩
    simp only [List.map_cons, List.sum_cons, pv_listOf]
    ring

/-- **A combination of labels and their reductions.** `L` contains coefficients, as functions of
`d - 4` and `T`, and labels, and `ρ` the reductions of the labels. If the remainders of the
reductions are small, and if the coefficient of each integral `cols` agrees with that of the
combination `r`, then the combination of the labels is `r`. -/
theorem bigO_core {L : List ((ℝ → ℝ → ℝ) × ℕ)} {ρ : ℕ → PRow} {q : Poly3} {v w : ℕ} {r : PRow}
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0)
    (h1 : ∀ a ∈ L, BigO badSet ((w + v : ℕ) : ℤ) fun d T =>
      a.1 (d - 4) T * (labelVal prob d T a.2 - colSum (ρ a.2) d T))
    (h2 : ∀ m : Fin 87, BigO badSet ((ords.getD m 0 + (w + v) : ℕ) : ℤ) fun d T =>
      (L.map fun a => a.1 (d - 4) T * (ρ a.2).red.val facs m (d - 4) T).sum -
        q.eval T (d - 4) 1 * r.red.val facs m (d - 4) T) :
    BigO badSet w fun d T => (q.eval T (d - 4) 1)⁻¹ *
      (L.map fun a => a.1 (d - 4) T * labelVal prob d T a.2).sum - colSum r d T := by
  obtain ⟨hne, hinv⟩ := near_eval hq h0
  have h3 := hinv.mul (BigO.list_sum h1)
  have h4 := hinv.mul (l := ((w + v : ℕ) : ℤ)) (BigO.sum (s := Finset.univ) fun m _ =>
    ((h2 m).mul (cols_order m)).le (l := ((w + v : ℕ) : ℤ)) (by push_cast; omega))
  refine ((h3.le (l := (w : ℤ)) (by push_cast; omega)).add
    (h4.le (l := (w : ℤ)) (by push_cast; omega))).congr fun T₀ h h' => ?_
  filter_upwards [hne T₀ h h'] with y hy
  have e1 := sum_swap (fun a : (ℝ → ℝ → ℝ) × ℕ => a.1 (y.1 - 4) y.2)
    (fun a (m : Fin 87) => (ρ a.2).red.val facs m (y.1 - 4) y.2)
    (fun m => labelVal prob y.1 y.2 (cols.getD m 0)) L
  have e2 : ∑ m : Fin 87, ((L.map fun a => a.1 (y.1 - 4) y.2 *
      (ρ a.2).red.val facs m (y.1 - 4) y.2).sum - q.eval y.2 (y.1 - 4) 1 *
        r.red.val facs m (y.1 - 4) y.2) * labelVal prob y.1 y.2 (cols.getD m 0) =
      (L.map fun a => a.1 (y.1 - 4) y.2 * colSum (ρ a.2) y.1 y.2).sum -
        q.eval y.2 (y.1 - 4) 1 * colSum r y.1 y.2 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e1]
    simp only [colSum, Finset.mul_sum, mul_assoc]
  rw [e2]
  simp only [mul_sub]
  rw [list_sum_sub]
  field_simp
  ring

/-- **From a certificate to the integrals `cols`**, as `bigO_cert`, with additional terms. -/
theorem bigO_certX {B : Box} {q : Poly3} {v p : ℕ} {s : ℤ} {k : ℕ} {ms : List (List ℤ × ℕ)}
    {ex : List (ℕ × Poly3)} {w : ℕ} {r : PRow}
    (H : certOkX tab W D J K E B q v s k ms ex w r = true) {f : ℝ → ℝ → ℝ} {w₀ : ℤ}
    (hf : BigO badSet w₀ fun d T => f d T - (rightComb B q s k ms).val prob d T) (hw : (w : ℤ) ≤ w₀)
    (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2) (hq : q.low v = [])
    (h0 : ∀ T : ℝ, 0 < T → T ∉ badSet → (q.high v).eval T 0 1 ≠ 0)
    (hx : ∀ u ∈ ex, u.2.low (w + v + p) = []) (hp : Poles prob (ex.map fun u => (u.1, p))) :
    BigO badSet w fun d T => f d T - colSum r d T := by
  obtain ⟨-, hinv⟩ := near_eval hq h0
  rw [certOkX, Bool.and_eq_true] at H
  obtain ⟨H1, H⟩ := H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, Nat.beq_eq] at H1
  obtain ⟨⟨⟨hB, hB'⟩, hK⟩, hJ⟩ := H1
  simp only [force_eq] at H
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
    Nat.succ_eq_add_one] at H
  obtain ⟨F', H, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ H
  obtain ⟨hM, u, H, hu⟩ := sumC_ok hF hB hB' ms (h := fun _ => 0) (u := [])
    (fun b => by simpa using Rp.zero) _ H
  obtain ⟨hX, u₁, H, hu₁⟩ := sumX_ok hF ex hu _ H
  obtain ⟨p₁, H, hp₁⟩ := loadK_ok _ _ H
  obtain ⟨p', H, hp'⟩ := negK_ok hp₁ _ H
  obtain ⟨hr, u', H, hu'⟩ := addR_ok hF hp' r hu₁ _ H
  have hlen : (ords.map fun p => p + (w + v) + E.headD 0).length = 87 := by
    rw [List.length_map, length_ords]
  let A (a : List ℤ × ℕ) : (ℝ → ℝ → ℝ) × ℕ :=
    (fun t x => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 x t 1, packLab k a.1)
  let A' (a : ℕ × Poly3) : (ℝ → ℝ → ℝ) × ℕ := (fun t x => a.2.eval x t 1, a.1)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have h1 := bigO_core (L := ms.map A ++ ex.map A') (ρ := fun κ => (look κ tab).2) (r := r) (w := w)
    hq h0 (fun a' h' => by
      rcases List.mem_append.1 h' with h'' | h''
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h''
        obtain ⟨h1, -, l, h2⟩ := hM a ha
        have h3 : BigO badSet (((w + v - (look (packLab k a.1) tab).1 : ℕ)) : ℤ) fun d T =>
            ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 T (d - 4) 1 :=
          ((regOn_const badSet ((s * powSign a.1 : ℤ) : ℝ)).mul (regOn_evL badSet l)).bigO_zpow
            (Near.of_forall fun d _ T _ => by rw [h2, zpow_natCast]; ring)
        exact (h3.mul (hL _ h1)).le (by push_cast; omega)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h''
        exact ((bigO_poly a.2 (hx a ha)).mul (hL _ (hX a ha).1)).le (by push_cast; omega))
    (fun m => by
      have hm : (m : ℕ) < (ords.map fun p => p + (w + v) + E.headD 0).length := by
        rw [hlen]; exact m.2
      have hm' : (m : ℕ) < ords.length := by rw [length_ords]; exact m.2
      obtain ⟨g, hg⟩ := testK_ok H hu' (fun i hi => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
        exact hJ p hp) m hm
      refine bigO_of_identity (f := fun t x => ((ms.map A ++ ex.map A').map fun a =>
          a.1 t x * (look a.2 tab).2.red.val facs m t x).sum - q.eval x t 1 * r.red.val facs m t x)
        factors hK (E := E) (g := g) (fun t x hx => ?_) (n := ords.getD m 0 + (w + v))
        (i := (ords.map fun p => p + (w + v) + E.headD 0).getD m 0) (by
          rw [List.getD_eq_getElem _ _ hm, List.getElem_map, List.getD_eq_getElem _ _ hm']
          omega)
      have hx : mon facs E t x ≠ 0 := hx
      rw [← hg t x]
      refine (eq_div_iff (mul_ne_zero hK' hx)).2 ?_
      have h1 : (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 x t 1 *
          (look (packLab k a.1) tab).2.red.val facs m t x).sum * (K * mon facs E t x) =
          (ms.map (termC tab facs K E B s k m t x)).sum := by
        rw [← List.sum_map_mul_right]
        refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
        rw [termC, cofR_eq (hM a ha).2.1 hK hx, mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hK' hx)]
      have h2 : (ex.map fun a => a.2.eval x t 1 * (look a.1 tab).2.red.val facs m t x).sum *
          (K * mon facs E t x) =
          (ex.map fun a => a.2.eval x t 1 * cofR facs K E (look a.1 tab).2 m t x).sum := by
        rw [← List.sum_map_mul_right]
        refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
        rw [cofR_eq (hX a ha).2 hK hx, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hK' hx)]
      have h3 : r.red.val facs m t x * (K * mon facs E t x) = cofR facs K E r m t x := by
        rw [cofR_eq hr hK hx, div_mul_cancel₀ _ (mul_ne_zero hK' hx)]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      simp only [Function.comp_def, A, A']
      rw [sub_mul, add_mul, h1, h2, mul_assoc, h3]
      simp only [Pi.zero_apply, zero_add, Pi.neg_apply, pv_listOf]
      ring)
  have h2 : BigO badSet w fun d T => (q.eval T (d - 4) 1)⁻¹ *
      (ex.map fun a => a.2.eval T (d - 4) 1 * labelVal prob d T a.1).sum := by
    refine (hinv.mul (l := ((w + v : ℕ) : ℤ)) (BigO.list_sum fun a ha => ?_)).le
      (by push_cast; omega)
    exact ((bigO_poly a.2 (hx a ha)).mul ((hp (a.1, p) (List.mem_map_of_mem ha)).superset
      (Finset.empty_subset _))).le (by push_cast; omega)
  refine (((hf.le hw).add h1).sub h2).congr (Near.of_forall fun d _ T _ => ?_)
  have h3 : (rightComb B q s k ms).val prob d T = (q.eval T (d - 4) 1)⁻¹ *
      (ms.map fun a => ((s * powSign a.1 : ℤ) : ℝ) * B.val a.2 T (d - 4) 1 *
        labelVal prob d T (packLab k a.1)).sum := by
    rw [rightComb, Comb.val, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [h3, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def, A, A']
  ring

/-- **From a row to the integrals `cols`**, as `bigO_label_den`, with additional terms of the
coefficients. -/
theorem bigO_label_extra {B : Box} {q q' : Poly3} {v p : ℕ} {c s : ℤ} {k κ : ℕ}
    {ms : List (List ℤ × ℕ)} {ex : List (ℕ × Poly3)} {w : ℕ} {r : PRow}
    (H : certOkX tab W D J K E B (q ++ q') v (c * s) k ms ex w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (w + v + p) = []) (hp : Poles prob [(κ, p)]) (hwp : 0 < w + p)
    (hx : ∀ u ∈ ex, u.2.low (w + v + p) = []) (hpx : Poles prob (ex.map fun u => (u.1, p))) :
    BigO badSet w fun d T => c * labelVal prob d T κ - colSum r d T := by
  obtain ⟨h1, h2, h3⟩ := bigO_den ((hf.superset hS).le hw)
    ((hp _ List.mem_cons_self).superset (Finset.empty_subset _)) hq
    (fun T h h' => h0 T h fun h'' => h' (hS h'')) hq' hwp
  refine bigO_certX H (w₀ := w) ?_ le_rfl hL h2 h3 hx hpx
  have h4 := ((regOn_const badSet (c : ℝ)).bigO_zpow (f := fun _ _ => (c : ℝ)) (k := 0)
    (Near.of_forall fun d _ T _ => by simp)).mul h1
  rw [zero_add] at h4
  exact h4.congr (Near.of_forall fun d _ T _ => by rw [val_rightComb_mul]; ring)

end QED.FourLoop.SetThree.Num.FinStep

end
