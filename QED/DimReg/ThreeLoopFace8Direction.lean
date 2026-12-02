/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineRel
public import QED.DimReg.ThreeLoopFace8Convergence
import QED.DimReg.ThreeLoopPolyEval

/-!
# Independence from the direction of sector continuation

For positive labels at an irrational dimension, both line values are evaluations
of the same finite partial integration formula. For the other labels, the
normalized raising equation reduces the total deficiency. The coefficients of
this equation at the integer label depend only on the label and dimension.
-/

public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane Irr
  eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.LineCont

variable {N : ℕ}

private def fixedCoefficient (z : ℂ) (t : PowTerm N) : PowTerm N :=
  ⟨fun _ => t.c z, t.Q, t.j⟩

private theorem fixedCoefficient_deriv (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (z : ℂ)
    (i : Fin N) (t : PowTerm N) :
    (t.deriv P a i).map (fixedCoefficient z) =
      (fixedCoefficient z t).deriv P (fun _ => a z) i := rfl

private theorem fixedCoefficient_powTerms (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (z : ℂ)
    (w : List (Fin N)) :
    (powTerms P a w).map (fixedCoefficient z) = powTerms P (fun _ => a z) w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [powTerms_append, powTerms_append, List.map_flatMap, ← ih, List.flatMap_map]
    simp only [fixedCoefficient_deriv]

private theorem powFamily_const_at (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (z : ℂ)
    (w : List (Fin N)) : powFamily P a w z = powFamily P (fun _ => a z) w z := by
  funext y
  unfold powFamily
  rw [← fixedCoefficient_powTerms P a z, List.map_map]
  rfl

private theorem cubeCont_congr_at {D D' : List (Fin N) → ℂ → (Fin N → ℝ) → ℂ}
    {s s' : ℂ → Fin N → ℂ} {z : ℂ} (hD : ∀ w, D w z = D' w z) (hs : s z = s' z) :
    ∀ L w E, cubeCont D s L w E z = cubeCont D' s' L w E z
  | [], w, E => by
    rw [cubeCont, cubeCont, hD w]
    congr 1
    funext j
    simp only [contExp, hs]
  | i :: L, w, E => by
    simp only [cubeCont, cubeCont_congr_at hD hs L, hs]

private theorem lpCont_congr_at (S : LPSectorData N) (K : ℕ) {ν ν' : ℂ → Fin N → ℂ}
    {d d' : ℂ → ℂ} {z : ℂ} (hν : ν z = ν' z) (hd : d z = d' z) :
    S.lpCont K ν d z = S.lpCont K ν' d' z := by
  unfold LPSectorData.lpCont
  refine Finset.sum_congr rfl fun T _ => congrArg List.sum ?_
  refine List.map_congr_left fun ps _ => ?_
  unfold LPSectorData.leafCont cubeMellinCont
  refine cubeCont_congr_at (fun w => ?_) ?_ _ _ _
  · rw [powFamily_const_at _ (fun l => d l / 2) z w,
      powFamily_const_at _ (fun l => d' l / 2) z w, hd]
  · funext i
    simp only [LPSectorData.leafS, hν, hd]

namespace LineFamily

private theorem lpCont_eq_Jline_near (F : LineFamily N) (n : Fin N → ℤ) (d : ℂ)
    (K : ℕ) (hK : F.Kof n d ≤ K) :
    F.Jline n d =ᶠ[𝓝[≠] (0 : ℂ)] F.S.lpCont K (lineNu F.w n) (lineD F.h d) := by
  refine eventuallyEq_nhdsNE_of_atRe (F.meromorphicOn_Jline n d) (fun l hl => ?_) ?_
    zero_mem_halfPlane
  · refine F.S.meromorphicAt_lpCont K (differentiable_lineNu _ _) (differentiable_lineD _ _)
      (fun T ps hps i => ?_)
    exact lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hK)) (F.reGt_Kof n d hl T ps hps i)
  · filter_upwards [F.eventually_Jline_eq n d, F.eventually_reGt n d 0] with l hj hl
    exact hj.2.symm.trans (F.S.lpIntegral_eq_lpCont K (differentiable_lineD _ _) hl)

private theorem val_pos_eq_norm_mul_cont (F : LineFamily N) (n : Fin N → ℤ)
    (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) (K : ℕ) (hK : F.Kof n d ≤ K) :
    F.val n d = F.normF n d 0 * F.S.lpCont K (lineNu F.w n) (lineD F.h d) 0 := by
  have hc : ContinuousAt (F.S.lpCont K (lineNu F.w n) (lineD F.h d)) 0 := by
    refine (F.S.analyticAt_lpCont K (differentiable_lineNu _ _) (differentiable_lineD _ _)
      (fun T ps hps i => ?_) (fun _ _ hps i j => F.leafS_ne_neg hn hd hps i j)).continuousAt
    exact lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hK))
      (F.reGt_Kof n d zero_mem_halfPlane T ps hps i)
  have he : F.Iline n d =ᶠ[𝓝[≠] (0 : ℂ)] fun l =>
      F.normF n d l * F.S.lpCont K (lineNu F.w n) (lineD F.h d) l :=
    (F.lpCont_eq_Jline_near n d K hK).mono fun l hl => by rw [Iline, hl]
  exact tendsto_nhds_unique ((F.tendsto_Iline n hd).congr' he)
    (((F.continuousAt_normF hd).mul hc).tendsto.mono_left nhdsWithin_le_nhds)

private theorem val_eq_raised_sum (F : LineFamily N) (i : Fin N) (n : Fin N → ℤ)
    {d : ℂ} (hd : Irr d) :
    F.val n d = ((F.R i).map fun t =>
      (t.1 : ℂ) * F.rho' i n d t.2 0 * F.val (n + natZ t.2) (d + 2)).sum := by
  have hr := F.nhdsNE_normalized (P := fun l => lineNu F.w n l i)
    (differentiable_lineNu _ _ _) (F.R i)
    (F.eventually_normalized (F.R i) (fun t ht => (F.raise_spec i t ht).2)
      (F.eventually_raise i n d))
  have he : F.Iline n d =ᶠ[𝓝[≠] (0 : ℂ)] fun l => ((F.R i).map fun t =>
      (t.1 : ℂ) * F.rho' i n d t.2 l * F.Iline (n + natZ t.2) (d + 2) l).sum := by
    filter_upwards [hr, F.eventually_lineNu_ne n i] with l hl hn
    apply mul_left_cancel₀ hn
    rw [hl, ← list_sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [F.rho_eq_mul i n d (F.raise_spec i t ht).1]
    ring
  have ht := TwoLoopSESector.tendsto_list_sum (F.R i) (f := fun t l =>
    (t.1 : ℂ) * F.rho' i n d t.2 l * F.Iline (n + natZ t.2) (d + 2) l) fun t _ =>
      (tendsto_const_nhds.mul ((F.analyticAt_rho' i n d t.2 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).mul (F.tendsto_Iline _ hd.add_two)
  exact tendsto_nhds_unique ((F.tendsto_Iline n hd).congr' he) ht

/-- Two certified line directions on the same sector data give the same normalized
value at any integer label and irrational dimension. -/
theorem val_eq_of_same_sector (F H : LineFamily N) (hS : F.S = H.S)
    (hLp : F.Lp = H.Lp) (hR : F.R = H.R) (n : Fin N → ℤ)
    {d : ℂ} (hd : Irr d) : F.val n d = H.val n d := by
  suffices hh : ∀ k, ∀ n : Fin N → ℤ, defic n ≤ k → ∀ d, Irr d → F.val n d = H.val n d from
    hh _ n le_rfl _ hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hk d hd
    by_cases hn : ∀ i, 1 ≤ n i
    · let K := max (F.Kof n d) (H.Kof n d)
      rw [F.val_pos_eq_norm_mul_cont n hn hd K (le_max_left _ _),
        H.val_pos_eq_norm_mul_cont n hn hd K (le_max_right _ _)]
      have hν : lineNu F.w n 0 = lineNu H.w n 0 := by funext i; simp [lineNu]
      have hD : lineD F.h d 0 = lineD H.h d 0 := by simp [lineD]
      rw [hS, lpCont_congr_at H.S K hν hD]
      simp only [normF, hLp, hν, hD]
    · push Not at hn
      obtain ⟨i, hi⟩ := hn
      rw [F.val_eq_raised_sum i n hd, H.val_eq_raised_sum i n hd]
      refine congrArg List.sum ?_
      rw [← hR]
      refine List.map_congr_left fun t ht => ?_
      have hlt : defic (n + natZ t.2) < k :=
        (defic_lt (by omega : n i ≤ 0) (F.raise_spec i t ht).1).trans_le hk
      rw [ih _ hlt _ le_rfl _ hd.add_two]
      simp only [rho', lineNu, lineD, hLp, mul_zero, add_zero]

end LineFamily

private theorem pullExp_getD_ge8 (k : ℕ) :
    ∀ (ps : List (Fin N × Fin N)) (α : List ℕ), α.getD k 0 ≤ (pullExp ps α).getD k 0
  | [], _ => le_rfl
  | p :: ps, α => by
    refine le_trans ?_ (pullExp_getD_ge8 k ps (pullStep p.1 p.2 α))
    rw [pullStep, getD_addAt]
    omega

private theorem leafForm_diagonal_ne_zero8 (D : List ℕ) (fl : List Bool)
    (ps : List (Fin N × Fin N)) (m : List ℕ) (k : Fin N) :
    (leafForm D fl ps m k).2.1.getD k 0 ≠ 0 := by
  have hp := pullExp_getD_ge8 (N := N) k ps (unitExp k)
  simp only [ZPoly.getD_unitExp, ↓reduceIte] at hp
  have h : 0 < pullZ ps k k := by
    unfold pullZ
    exact_mod_cast (Nat.zero_lt_one.trans_le hp)
  simp only [leafForm, getD_map_finRange]
  split_ifs
  · exact neg_ne_zero.mpr h.ne'
  · exact h.ne'

/-- Convergence along the proposed direction through all integer labels
certifies strictly positive leaf slopes for that direction. -/
theorem LineFamily.slope_ge_of_eventually_converges (F : LineFamily N)
    (w : Fin N → ℕ) (h : ℕ)
    (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l))
    {T : Finset (Fin N)} {ps : List (Fin N × Fin N)} (hps : ps ∈ (F.S.tree T).paths)
    (k : Fin N) : 1 ≤ slopeZ w h (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k) := by
  set f := leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k
  let a := f.2.1.getD k 0
  have ha : a ≠ 0 := leafForm_diagonal_ne_zero8 _ _ _ _ _
  let n : Fin N → ℤ := Pi.single k (-((|f.1| + 1) * a))
  have hs : ∑ i : Fin N, (f.2.1.getD i 0 : ℝ) * n i =
      (a : ℝ) * (-((|f.1| + 1 : ℤ) * a) : ℤ) := by
    rw [Finset.sum_eq_single k (fun i _ hik => ?_) (by simp)]
    · simp [n, a]
    · simp [n, Pi.single_eq_of_ne hik]
  have hbase : baseRe f n 0 ≤ 0 := by
    have ha' : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      exact_mod_cast (show (1 : ℤ) ≤ a ^ 2 by
        have : 0 < a ^ 2 := by positivity
        omega)
    rw [baseRe, hs, zero_re]
    push_cast
    simp only [zero_div, mul_zero, add_zero]
    have h := mul_le_mul_of_nonneg_left ha' (show 0 ≤ |(f.1 : ℝ)| + 1 by positivity)
    nlinarith only [h, le_abs_self (f.1 : ℝ)]
  by_contra hl
  have hl' : (slopeZ w h f : ℝ) ≤ 0 := by exact_mod_cast (show slopeZ w h f ≤ 0 by omega)
  have he : ∀ᶠ l in atRe, 0 < l.re ∧ 0 < baseRe f n 0 + slopeZ w h f * l.re := by
    filter_upwards [TwoLoopSESector.eventually_re_gt 0, hconv n] with l hl hc
    have hh := F.S.reGt_of_lpConvergent (ν := lineNu w n) (d := lineD h 0)
      (differentiable_lineD h 0) hc T ps hps k
    rw [F.leafS_eq, re_eval_line] at hh
    exact ⟨hl, hh⟩
  obtain ⟨V, -, ⟨l, hl⟩, -, hV⟩ := TwoLoopSESector.exists_open_of_atRe he
  obtain ⟨hlr, hleaf⟩ := hV l hl
  linarith [mul_nonpos_of_nonpos_of_nonneg hl' hlr.le]

/-- Reuse the same certified polynomial and raising data with a different
direction, justified by convergence through all shifted labels. -/
@[expose] def LineFamily.withCertifiedDirection (F : LineFamily N)
    (w : Fin N → ℕ) (h : ℕ) (hw : ∀ i, 1 ≤ w i) (hh : 1 ≤ h)
    (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l)) :
    LineFamily N where
  S := F.S
  w := w
  h := h
  one_le_w := hw
  one_le_h := hh
  Lp := F.Lp
  G' := F.G'
  pos := F.pos
  deriv := F.deriv
  R := F.R
  raise := F.raise
  raise_spec := F.raise_spec
  line T ps hp k := by
    simp only [formOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨F.slope_ge_of_eventually_converges w h hconv hp k, ?_⟩
    by_cases hz : (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).2.2 = 0
    · simp only [hz, bne_self_eq_false, Bool.false_or, List.all_eq_true, decide_eq_true_eq]
      exact fun i _ => (F.dfree hp k hz).1 i
    · simp [hz]

end QED.DimReg.LineCont
