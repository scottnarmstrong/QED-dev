/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineRel
public import QED.DimReg.ThreeLoopFace8MellinLine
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

namespace LineFamily

private theorem Jline_eq_of_same_sector (F H : LineFamily N) (hS : F.S = H.S) (n : Fin N → ℤ)
    (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) : F.Jline n d 0 = H.Jline n d 0 := by
  have hc := H.eventually_Jline_eq n d
  rw [← hS] at hc
  obtain ⟨J, hm, hJ, h0, he⟩ := F.exists_lpLine_pos_of_eventually_converges H.w H.h n hn hd
    (hc.mono fun _ h => h.1)
  have hJH := eventuallyEq_nhdsNE_of_atRe hm (H.meromorphicOn_Jline n d)
    ((he.and hc).mono fun _ h => h.1.trans h.2.2) zero_mem_halfPlane
  rw [← h0]
  exact tendsto_nhds_unique ((hJ.tendsto.mono_left nhdsWithin_le_nhds).congr' hJH)
    ((H.continuousAt_Jline_pos hn hd).tendsto.mono_left nhdsWithin_le_nhds)

private theorem val_pos_eq (F : LineFamily N) (n : Fin N → ℤ) (hn : ∀ i, 1 ≤ n i) {d : ℂ}
    (hd : Irr d) : F.val n d = F.normF n d 0 * F.Jline n d 0 :=
  tendsto_nhds_unique (F.tendsto_Iline n hd)
    ((F.continuousAt_Iline_pos hn hd).tendsto.mono_left nhdsWithin_le_nhds)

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

/-- Two line directions for the same polynomial give the same normalized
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
    · rw [F.val_pos_eq n hn hd, H.val_pos_eq n hn hd, F.Jline_eq_of_same_sector H hS n hn hd]
      have hν : lineNu F.w n 0 = lineNu H.w n 0 := by funext i; simp [lineNu]
      have hD : lineD F.h d 0 = lineD H.h d 0 := by simp [lineD]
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
theorem TreeFamily.slope_ge_of_eventually_converges (F : TreeFamily N)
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

/-- `TreeFamily.slope_ge_of_eventually_converges` for a line family with sector trees. -/
theorem LineFamily.slope_ge_of_eventually_converges (F : LineFamily N) [hF : F.Tree]
    (w : Fin N → ℕ) (h : ℕ)
    (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l))
    {T : Finset (Fin N)} {ps : List (Fin N × Fin N)} (hps : ps ∈ (F.S.tree T).paths)
    (k : Fin N) : 1 ≤ slopeZ w h (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k) := by
  obtain ⟨T, rfl⟩ := hF
  exact T.slope_ge_of_eventually_converges w h hconv hps k

/-- The certified trees with another direction along which the integrals converge. -/
@[expose] def TreeFamily.withDirection (F : TreeFamily N)
    (w : Fin N → ℕ) (h : ℕ) (hw : ∀ i, 1 ≤ w i) (hh : 1 ≤ h)
    (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l)) :
    TreeFamily N where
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

/-- Reuse the same certified polynomial and raising data with a different
direction, justified by convergence through all shifted labels. -/
@[expose] noncomputable def LineFamily.withCertifiedDirection (F : LineFamily N) [hF : F.Tree]
    (w : Fin N → ℕ) (h : ℕ) (hw : ∀ i, 1 ≤ w i) (hh : 1 ≤ h)
    (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l)) :
    LineFamily N :=
  (hF.T.withDirection w h hw hh (by rw [hF.eq] at hconv; exact hconv)).toLineFamily

noncomputable instance (F : LineFamily N) [F.Tree] (w : Fin N → ℕ) (h : ℕ) (hw : ∀ i, 1 ≤ w i)
    (hh : 1 ≤ h) (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l)) :
    (F.withCertifiedDirection w h hw hh hconv).Tree := ⟨_, rfl⟩

theorem LineFamily.withCertifiedDirection_S (F : LineFamily N) [hF : F.Tree] (w : Fin N → ℕ)
    (h : ℕ) (hw : ∀ i, 1 ≤ w i) (hh : 1 ≤ h) (hconv : ∀ n : Fin N → ℤ, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h 0 l)) :
    (F.withCertifiedDirection w h hw hh hconv).S = F.S :=
  (congrArg LineFamily.S hF.eq).symm

end QED.DimReg.LineCont
