/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineVal
public import QED.DimReg.ThreeLoopFace8Convergence

/-!
# Changing the line after shifting all exponents to positive labels

During Mellin integration by parts, a shifted coordinate can be held fixed
while the exponents in the remaining coordinates grow. At positive labels
the sector formula is continuous at the common endpoint. The proof uses
nonnegative slopes, allowing the fixed coordinates to have slope zero.
-/

@[expose] public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane zero_mem_halfPlane Irr
  eventually_re_gt eventuallyEq_nhdsNE_of_atRe)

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

namespace TreeFamily

private theorem lpCont_eq_Jline_near (F : TreeFamily N) (n : Fin N → ℤ) (d : ℂ)
    (K : ℕ) (hK : F.Kof n d ≤ K) :
    F.Jline n d =ᶠ[𝓝[≠] (0 : ℂ)] F.S.lpCont K (lineNu F.w n) (lineD F.h d) := by
  refine eventuallyEq_nhdsNE_of_atRe (F.meromorphicOn_Jline n d) (fun l hl => ?_) ?_
    zero_mem_halfPlane
  · refine F.S.meromorphicAt_lpCont K (differentiable_lineNu _ _) (differentiable_lineD _ _)
      (fun T ps hps i => ?_)
    exact lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hK)) (F.reGt_Kof n d hl T ps hps i)
  · filter_upwards [F.eventually_Jline_eq n d, F.eventually_reGt n d 0] with l hj hl
    exact hj.2.symm.trans (F.S.lpIntegral_eq_lpCont K (differentiable_lineD _ _) hl)

private theorem Jline_pos_eq_cont (F : TreeFamily N) (n : Fin N → ℤ)
    (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) (K : ℕ) (hK : F.Kof n d ≤ K) :
    F.Jline n d 0 = F.S.lpCont K (lineNu F.w n) (lineD F.h d) 0 := by
  have hc : ContinuousAt (F.S.lpCont K (lineNu F.w n) (lineD F.h d)) 0 := by
    refine (F.S.analyticAt_lpCont K (differentiable_lineNu _ _) (differentiable_lineD _ _)
      (fun T ps hps i => ?_) (fun _ _ hps i j => F.leafS_ne_neg hn hd hps i j)).continuousAt
    exact lt_of_le_of_lt (neg_le_neg (by exact_mod_cast hK))
      (F.reGt_Kof n d zero_mem_halfPlane T ps hps i)
  exact tendsto_nhds_unique
    (((F.continuousAt_Jline_pos hn hd).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (F.lpCont_eq_Jline_near n d K hK))
    (hc.tendsto.mono_left nhdsWithin_le_nhds)

private theorem nonneg_slope_of_convergent_line (F : TreeFamily N) (w : Fin N → ℕ) (h : ℕ)
    (n : Fin N → ℤ) (d : ℂ)
    (hc : ∀ᶠ l in atRe, LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h d l))
    {T : Finset (Fin N)} {ps : List (Fin N × Fin N)} (hps : ps ∈ (F.S.tree T).paths)
    (i : Fin N) : 0 ≤ slopeZ w h (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) i) := by
  let f := leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) i
  by_contra hn
  change ¬ 0 ≤ slopeZ w h f at hn
  have hn' : (slopeZ w h f : ℝ) ≤ -1 := by exact_mod_cast (show slopeZ w h f ≤ -1 by omega)
  have he : ∀ᶠ l in atRe, |baseRe f n d| + 1 < l.re ∧
      0 < baseRe f n d + slopeZ w h f * l.re := by
    filter_upwards [eventually_re_gt (|baseRe f n d| + 1), hc] with l hl hc
    have hh := F.S.reGt_of_lpConvergent (ν := lineNu w n) (d := lineD h d)
      (differentiable_lineD h d) hc T ps hps i
    rw [F.leafS_eq, re_eval_line] at hh
    exact ⟨hl, hh⟩
  obtain ⟨V, -, ⟨l, hl⟩, -, hV⟩ := TwoLoopSESector.exists_open_of_atRe he
  obtain ⟨hl', hp⟩ := hV l hl
  have hlpos : 0 ≤ l.re := by linarith [abs_nonneg (baseRe f n d)]
  linarith [le_abs_self (baseRe f n d), mul_le_mul_of_nonneg_right hn' hlpos]

private theorem exists_K_of_convergent_line (F : TreeFamily N) (w : Fin N → ℕ) (h : ℕ)
    (n : Fin N → ℤ) (d : ℂ)
    (hc : ∀ᶠ l in atRe, LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h d l)) :
    ∃ K : ℕ, ∀ l ∈ halfPlane, F.S.ReGt (lineNu w n) (lineD h d) (-K) l := by
  obtain ⟨K, hK⟩ := F.exists_bound fun T ps i =>
    ⌈|baseRe (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) i) n d|⌉₊ +
    (slopeZ w h (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) i)).toNat + 1
  refine ⟨K, fun l hl T ps hps i => ?_⟩
  rw [F.leafS_eq, re_eval_line]
  let f := leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) i
  have hs : 0 ≤ slopeZ w h f := F.nonneg_slope_of_convergent_line w h n d hc hps i
  have hb : (⌈|baseRe f n d|⌉₊ : ℝ) + ((slopeZ w h f).toNat : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast hK T ps hps i
  have hc : ((slopeZ w h f).toNat : ℝ) = (slopeZ w h f : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hs
  rw [hc] at hb
  have hsl : (0 : ℝ) ≤ (slopeZ w h f : ℝ) := by exact_mod_cast hs
  have hl' : -1 < l.re := hl
  change -(K : ℝ) < baseRe f n d + (slopeZ w h f : ℝ) * l.re
  linarith [Nat.le_ceil |baseRe f n d|, neg_abs_le (baseRe f n d),
    mul_le_mul_of_nonneg_left hl'.le hsl]

/-- At a positive label, a convergent affine line with some fixed coordinates has the
same unnormalized endpoint as the original certified line. -/
theorem exists_lpLine_pos_of_eventually_converges (F : TreeFamily N)
    (w : Fin N → ℕ) (h : ℕ) (n : Fin N → ℤ) (hn : ∀ i, 1 ≤ n i)
    {d : ℂ} (hd : Irr d)
    (hc : ∀ᶠ l in atRe, LPConvergent (fun x => F.S.G.eval x) (lineNu w n l) (lineD h d l)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧ J 0 = F.Jline n d 0 ∧
      ∀ᶠ l in atRe, J l =
        lpIntegral (fun x => F.S.G.eval x) (lineNu w n l) (lineD h d l) := by
  obtain ⟨K, hK⟩ := F.exists_K_of_convergent_line w h n d hc
  let K' := max K (F.Kof n d)
  let J := F.S.lpCont K' (lineNu w n) (lineD h d)
  have hK' : ∀ l ∈ halfPlane, F.S.ReGt (lineNu w n) (lineD h d) (-(K' : ℝ)) l := by
    intro l hl T ps hps i
    exact (neg_le_neg (by exact_mod_cast le_max_left K (F.Kof n d) :
      (K : ℝ) ≤ (K' : ℝ))).trans_lt (hK l hl T ps hps i)
  have hν : lineNu w n 0 = lineNu F.w n 0 := by funext i; simp [lineNu]
  have hD : lineD h d 0 = lineD F.h d 0 := by simp [lineD]
  have hJ : ContinuousAt J 0 := by
    refine (F.S.analyticAt_lpCont K' (differentiable_lineNu w n) (differentiable_lineD h d)
      (hK' 0 zero_mem_halfPlane) fun T ps hps i j => ?_).continuousAt
    simpa only [LPSectorData.leafS, hν, hD] using F.leafS_ne_neg hn hd hps i j
  refine ⟨J, fun l hl => ?_, hJ, ?_, ?_⟩
  · exact F.S.meromorphicAt_lpCont _ (differentiable_lineNu w n) (differentiable_lineD h d)
      (hK' l hl)
  · rw [F.Jline_pos_eq_cont n hn hd K' (le_max_right _ _)]
    exact lpCont_congr_at F.S K' hν hD
  · filter_upwards [hc] with l hcl
    have hleaf := F.S.reGt_of_lpConvergent (ν := lineNu w n) (d := lineD h d)
      (differentiable_lineD h d) hcl
    exact (F.S.lpIntegral_eq_lpCont _ (differentiable_lineD h d) hleaf).symm

/-- **The line family of certified sector trees.** -/
noncomputable def toLineFamily (F : TreeFamily N) : LineFamily N where
  S := ⟨F.S.G⟩
  w := F.w
  one_le_w := F.one_le_w
  h := F.h
  one_le_h := F.one_le_h
  Lp := F.Lp
  G' := F.G'
  pos := F.pos
  deriv := F.deriv
  R := F.R
  raise := F.raise
  raise_spec := F.raise_spec
  Jline := F.Jline
  meromorphicOn_Jline := F.meromorphicOn_Jline
  eventually_Jline_eq := F.eventually_Jline_eq
  continuousAt_Jline_pos := F.continuousAt_Jline_pos
  exists_lpLine_pos_of_eventually_converges := F.exists_lpLine_pos_of_eventually_converges

end TreeFamily

/-! ### Line families that come from sector trees -/

/-- Sector data for the polynomial of a line family. -/
class LineSource.Tree (S : LineSource N) where
  /-- The sector data. -/
  T : LPSectorData N
  eq : S = ⟨T.G⟩

/-- The line family comes from certified sector trees. -/
class LineFamily.Tree (F : LineFamily N) where
  /-- The certified trees. -/
  T : TreeFamily N
  eq : F = T.toLineFamily

noncomputable instance (F : LineFamily N) [F.Tree] : F.S.Tree :=
  ⟨(LineFamily.Tree.T F).S, congrArg LineFamily.S LineFamily.Tree.eq⟩

namespace LineSource

variable (S : LineSource N) [S.Tree]

/-- The splitting tree of each box. -/
abbrev tree := (Tree.T S).tree
/-- Bounds for the partial degrees. -/
abbrev D := (Tree.T S).D
/-- The minimal exponent on a leaf. -/
abbrev leafMin := (Tree.T S).leafMin
/-- The leaf exponents along a curve. -/
noncomputable abbrev leafS := (Tree.T S).leafS
/-- All leaf exponents have real part `> c`. -/
abbrev ReGt := (Tree.T S).ReGt

theorem lpConvergent_of_re {ν : ℂ → Fin N → ℂ} {d : ℂ → ℂ} (hd : Differentiable ℂ d) {l : ℂ}
    (h : S.ReGt ν d 0 l) : LPConvergent (fun x => S.G.eval x) (ν l) (d l) := by
  rw [Tree.eq (S := S)]
  exact (Tree.T S).lpConvergent_of_re hd h

end LineSource

namespace LineFamily

variable (F : LineFamily N) [hF : F.Tree]

theorem leafS_eq (T : Finset (Fin N)) (ps : List (Fin N × Fin N)) (ν : ℂ → Fin N → ℂ)
    (d : ℂ → ℂ) (l : ℂ) (k : Fin N) :
    F.S.leafS T ps ν d l k =
      (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).eval (ν l) (d l) :=
  hF.T.leafS_eq T ps ν d l k

theorem slope_ge {T : Finset (Fin N)} {ps : List (Fin N × Fin N)}
    (hps : ps ∈ (F.S.tree T).paths) (k : Fin N) :
    1 ≤ slopeZ F.w F.h (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k) := by
  obtain ⟨T, rfl⟩ := hF
  exact T.slope_ge hps k

theorem dfree {T : Finset (Fin N)} {ps : List (Fin N × Fin N)}
    (hps : ps ∈ (F.S.tree T).paths) (k : Fin N)
    (h0 : (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).2.2 = 0) :
    (∀ i : Fin N, 0 ≤ (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).2.1.getD i 0) ∧
      1 ≤ (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).1 +
        ∑ i : Fin N, (leafForm F.S.D (flagsOf T) ps (F.S.leafMin T ps) k).2.1.getD i 0 :=
  hF.T.dfree hps k h0

theorem re_leafS_line {T : Finset (Fin N)} {ps : List (Fin N × Fin N)}
    (hps : ps ∈ (F.S.tree T).paths) (k : Fin N) (n : Fin N → ℤ) (d₀ : ℂ) :
    ∃ f : AffForm, 1 ≤ slopeZ F.w F.h f ∧ ∀ l,
      (F.S.leafS T ps (lineNu F.w n) (lineD F.h d₀) l k).re =
        baseRe f n d₀ + slopeZ F.w F.h f * l.re :=
  ⟨_, F.slope_ge hps k, fun l => by rw [leafS_eq, re_eval_line]⟩

/-- A common bound for finitely many leaf quantities. -/
theorem exists_bound (B : Finset (Fin N) → List (Fin N × Fin N) → Fin N → ℕ) :
    ∃ K : ℕ, ∀ T, ∀ ps ∈ (F.S.tree T).paths, ∀ k, B T ps k ≤ K :=
  hF.T.exists_bound B

/-- A `K` for which all leaf exponents have `re > -K` on the half-plane `re λ > -1`. -/
theorem exists_K (n : Fin N → ℤ) (d₀ : ℂ) :
    ∃ K : ℕ, ∀ l ∈ halfPlane, F.S.ReGt (lineNu F.w n) (lineD F.h d₀) (-K) l := by
  obtain ⟨T, rfl⟩ := hF
  exact T.exists_K n d₀

/-- The `K` of `exists_K`. -/
noncomputable def Kof (n : Fin N → ℤ) (d₀ : ℂ) : ℕ := Classical.choose (F.exists_K n d₀)

theorem reGt_Kof (n : Fin N → ℤ) (d₀ : ℂ) {l : ℂ} (hl : l ∈ halfPlane) :
    F.S.ReGt (lineNu F.w n) (lineD F.h d₀) (-(F.Kof n d₀)) l :=
  Classical.choose_spec (F.exists_K n d₀) l hl

/-- For `re λ` large, all leaf exponents have real part `> c`. -/
theorem eventually_reGt (n : Fin N → ℤ) (d₀ : ℂ) (c : ℝ) :
    ∀ᶠ l in atRe, F.S.ReGt (lineNu F.w n) (lineD F.h d₀) c l := by
  obtain ⟨T, rfl⟩ := hF
  exact T.eventually_reGt n d₀ c

theorem leafS_ne_neg {m : Fin N → ℤ} (hm : ∀ j, 1 ≤ m j) {d₀ : ℂ} (hd : Irr d₀)
    {T : Finset (Fin N)} {ps : List (Fin N × Fin N)} (hps : ps ∈ (F.S.tree T).paths)
    (k : Fin N) (j : ℕ) : F.S.leafS T ps (lineNu F.w m) (lineD F.h d₀) 0 k + j ≠ 0 := by
  obtain ⟨T, rfl⟩ := hF
  exact T.leafS_ne_neg hm hd hps k j

/-- Where all leaf exponents are positive, the continued integral is the integral. -/
theorem lpIntegral_eq_Jline {n : Fin N → ℤ} {d₀ l : ℂ}
    (hl : F.S.ReGt (lineNu F.w n) (lineD F.h d₀) 0 l) :
    lpIntegral (fun x => F.S.G.eval x) (lineNu F.w n l) (lineD F.h d₀ l) = F.Jline n d₀ l := by
  obtain ⟨T, rfl⟩ := hF
  exact T.S.lpIntegral_eq_lpCont _ (differentiable_lineD _ _) hl

end LineFamily

end QED.DimReg.LineCont
