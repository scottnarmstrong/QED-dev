/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Def

/-!
# Six-line masters through a certified sector continuation

The set (d) master `I₃` is defined (`QED/ThreeLoopD/SetDMastersI3Def.lean`) as its
Lee–Pomeransky integral over six Schwinger parameters, continued by one subtraction per
coordinate in each sector of a certified sector decomposition. This file isolates that
construction for an arbitrary six-variable polynomial `G = U + F`, for the masters `I₆` and `I₇`
of set (e).

`SetESixLine` holds `G`, a splitting tree for each of the 64 boxes, the line that may be squared,
and kernel checks of the sector conditions and of the leaf exponents. In dimension `4 - 2ε` a leaf
exponent is `A - B ε` with integers `A`, `B`; the checks give `A ≥ 0`, and `B < 0` when `A = 0`
(ultraviolet poles only), and `A ≥ 1` with the squared line. Hence, for `|re ε| < 1/40`:

* `SetESixLine.lp_eq_integral`: on `0 < re ε` (for the squared line, everywhere) the continuation
  is the absolutely convergent Lee–Pomeransky integral (`SetESixLine.lpConvergent`);
* `SetESixLine.analyticAt_lp`: it is analytic for `ε ≠ 0` (for the squared line, everywhere);
* `SetESixLine.meromorphicAt_lp`: it is meromorphic.

By the identity theorem these properties determine it: the definition involves no
integration-by-parts relation.
-/

@[expose] public section

open Complex Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop QED.DimReg.LineCont
open QED.ThreeLoopD

namespace QED.ThreeLoopE

/-! ### The checks -/

/-- Box substitution on the exponent lists of a six-variable polynomial. -/
def setESixBoxPoly (G : NPoly) (D : List ℕ) (fl : List Bool) : NPoly :=
  G.map fun t =>
    ((List.finRange 6).map fun i =>
      if fl.getD i false then D.getD i 0 - t.1.getD i 0 else t.1.getD i 0, t.2)

theorem setESixBoxPoly_eq (G : NPoly) (D : List ℕ) (fl : List Bool) :
    setESixBoxPoly G D fl = boxPolyF (flagSet (N := 6) fl) D G := by
  simp only [setESixBoxPoly, boxPolyF, boxExpF, mem_flagSet]
  rfl

/-- The splitting tree of the box with index `b`, from packed data. -/
def setESixTree (trees : List (List ℕ)) (b : ℕ) : SplitTree 6 :=
  i3DecodeTree (trees.getD b [])

/-- The sector check and the check of the convergence direction `(w, h)` on the box `b`. -/
def setESixBoxOk (G : NPoly) (D : List ℕ) (trees : List (List ℕ)) (w : Fin 6 → ℕ) (h : ℕ)
    (b : ℕ) : Bool :=
  let fl := bitsOf 6 b
  pchk3 h (setESixTree trees b) (prune ((setESixBoxPoly G D fl).map Prod.fst)) (vec3 6 D fl w h)

/-- The bounds on a leaf exponent `A - B ε`, at unit powers and with the line `dot` squared. -/
def setESixFormOk (dot : Fin 6) (f : AffForm) : Bool :=
  let A := i3FormBase f
  let A' := A + f.2.1.getD dot 0
  decide ((A = 0 ∧ -4 ≤ f.2.2 ∧ f.2.2 < 0) ∨ (1 ≤ A ∧ -(30 * A) ≤ f.2.2 ∧ f.2.2 ≤ 30 * A)) &&
    decide (1 ≤ A' ∧ -(30 * A') ≤ f.2.2 ∧ f.2.2 ≤ 30 * A')

/-- The check of all leaf exponents of the box `b`. -/
def setESixFormsOk (G : NPoly) (D : List ℕ) (trees : List (List ℕ)) (dot : Fin 6) (b : ℕ) :
    Bool :=
  let fl := bitsOf 6 b
  let P := setESixBoxPoly G D fl
  (setESixTree trees b).paths.all fun p =>
    (leafForms D fl p (NPoly.minE (P.pull p))).all (setESixFormOk dot)

/-- Certified data of a six-line integral in dimension `4 - 2ε`. -/
structure SetESixLine where
  /-- The Lee–Pomeransky polynomial `U + F`. -/
  G : NPoly
  /-- Bounds for the partial degrees. -/
  D : List ℕ
  /-- The packed splitting trees of the 64 boxes. -/
  trees : List (List ℕ)
  /-- The line that is squared in the finite companion integral. -/
  dot : Fin 6
  /-- The direction of the powers along which the integral becomes convergent. -/
  w : Fin 6 → ℕ
  /-- The direction of half the dimension along which the integral becomes convergent. -/
  h : ℕ
  one_le_h : 1 ≤ h
  deg_ok : ∀ t ∈ G, ∀ i : Fin 6, t.1.getD i 0 ≤ D.getD i 0
  coef_ne : ∀ t ∈ G, t.2 ≠ 0
  ne_nil : G ≠ []
  w_le : ∀ i : Fin 6, w i ≤ h * D.getD i 0
  box_ok : ∀ b < 64, setESixBoxOk G D trees w h b = true
  forms_ok : ∀ b < 64, setESixFormsOk G D trees dot b = true

namespace SetESixLine

variable (M : SetESixLine)

theorem box_check (T : Finset (Fin 6)) :
    (⟨setESixTree M.trees (flagIdx (flagsOf T)), [boxPolyF T M.D M.G]⟩ : SDCert 6).check = true ∧
    ∀ ps ∈ (setESixTree M.trees (flagIdx (flagsOf T))).paths, ∀ k,
      formOk M.w M.h
        (leafForm M.D (flagsOf T) ps (NPoly.minE ((boxPolyF T M.D M.G).pull ps)) k) = true := by
  have h := M.box_ok _ (i3FlagIdx_lt T)
  unfold setESixBoxOk at h
  rw [i3Bits_flags] at h
  have hn : ∀ t ∈ setESixBoxPoly M.G M.D (flagsOf T), t.2 ≠ 0 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact M.coef_ne u hu
  have hh := check_of_pchk3 (fun i _ => M.w_le i) hn h
  rwa [setESixBoxPoly_eq, flagSet_flagsOf] at hh

/-- The certified sector decomposition. -/
def sector : LPSectorData 6 where
  G := M.G
  D := M.D
  tree T := setESixTree M.trees (flagIdx (flagsOf T))
  deg := M.deg_ok
  check T := (M.box_check T).1

/-- The form `A - B ε` of a leaf exponent. -/
def leaf (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) : AffForm :=
  leafForm M.D (flagsOf T) ps (M.sector.leafMin T ps) k

theorem leaf_ok {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (M.sector.tree T).paths) (k : Fin 6) :
    setESixFormOk M.dot (M.leaf T ps k) = true := by
  have h := M.forms_ok _ (i3FlagIdx_lt T)
  unfold setESixFormsOk at h
  dsimp only at h
  rw [i3Bits_flags, setESixBoxPoly_eq, flagSet_flagsOf] at h
  simp only [sector] at hps
  have h' := List.all_eq_true.mp h ps hps
  unfold leafForms at h'
  exact List.all_eq_true.mp h' _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

theorem slope_pos {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)}
    (hps : ps ∈ (M.sector.tree T).paths) (k : Fin 6) :
    1 ≤ slopeZ M.w M.h (M.leaf T ps k) := by
  have h := (M.box_check T).2 ps hps k
  simp only [formOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem leafS_eq (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (ν : ℂ → Fin 6 → ℂ)
    (d : ℂ → ℂ) (l : ℂ) (k : Fin 6) :
    M.sector.leafS T ps ν d l k = (M.leaf T ps k).eval (ν l) (d l) := by
  rw [leaf, ← leafExp_eq_eval_leafForm, flagSet_flagsOf]
  rfl

theorem eval_pos {x : Fin 6 → ℝ} (hx : x ∈ posOrthant 6) : 0 < M.G.eval x := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ M.ne_nil
  exact NPoly.eval_pos_of_mem ht (Nat.pos_of_ne_zero (M.coef_ne t ht)) hx

/-! ### The physical line `d = 4 - 2ε` -/

/-- The powers of the lines: all `1`, or `2` on the line `dot` for the finite companion. -/
def nu (dotted : Bool) (i : Fin 6) : ℂ := if dotted && i == M.dot then 2 else 1

/-- **The continued Lee–Pomeransky integral** in dimension `4 - 2ε`. -/
noncomputable def lp (dotted : Bool) : ℂ → ℂ :=
  M.sector.lpCont 1 (fun _ => M.nu dotted) i3PhysDim

/-- The constant term of a leaf exponent, including the optional squared line. -/
def base (dotted : Bool) (f : AffForm) : ℤ :=
  i3FormBase f + if dotted then f.2.1.getD M.dot 0 else 0

theorem nu_eq (dotted : Bool) (i : Fin 6) :
    M.nu dotted i = 1 + if dotted = true then (if i = M.dot then 1 else 0) else 0 := by
  cases dotted
  · simp [nu]
  · by_cases h : i = M.dot
    · simp [nu, h]; norm_num
    · simp [nu, h]

theorem eval_phys (f : AffForm) (dotted : Bool) (ε : ℂ) :
    f.eval (M.nu dotted) (i3PhysDim ε) = (M.base dotted f : ℂ) - (f.2.2 : ℂ) * ε := by
  simp only [AffForm.eval, i3PhysDim, base, i3FormBase, sum_map_finRange, nu_eq]
  cases dotted
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_one]
    push_cast
    ring
  · simp only [↓reduceIte, mul_add, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    push_cast
    ring

theorem leafS_phys (dotted : Bool) (ε : ℂ) (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6))
    (k : Fin 6) :
    M.sector.leafS T ps (fun _ => M.nu dotted) i3PhysDim ε k =
      (M.base dotted (M.leaf T ps k) : ℂ) - ((M.leaf T ps k).2.2 : ℂ) * ε := by
  rw [M.leafS_eq, M.eval_phys]

private theorem mul_lt_of_bound {A B : ℤ} {x : ℝ} (hx : |x| < 1 / 40) (hA : 1 ≤ A)
    (hl : -(30 * A) ≤ B) (hu : B ≤ 30 * A) : (B : ℝ) * x < A := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hB : |(B : ℝ)| ≤ 30 * A :=
    abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have h1 : (B : ℝ) * x ≤ |(B : ℝ)| * |x| := (le_abs_self _).trans (abs_mul _ _).le
  nlinarith [abs_nonneg x, abs_nonneg (B : ℝ), mul_le_mul_of_nonneg_right hB (abs_nonneg x)]

/-- The real part of a leaf exponent is positive, or the exponent is `c ε` with `0 < c ≤ 4`. -/
theorem leafS_re (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) {T : Finset (Fin 6)}
    {ps : List (Fin 6 × Fin 6)} (hps : ps ∈ (M.sector.tree T).paths) (k : Fin 6) :
    0 < (M.sector.leafS T ps (fun _ => M.nu dotted) i3PhysDim ε k).re ∨
      dotted = false ∧ ∃ c : ℤ, 0 < c ∧ c ≤ 4 ∧
        M.sector.leafS T ps (fun _ => M.nu dotted) i3PhysDim ε k = (c : ℂ) * ε := by
  rw [leafS_phys]
  have h := M.leaf_ok hps k
  set f := M.leaf T ps k
  simp only [setESixFormOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpos {A : ℤ} (hA : 1 ≤ A) (hl : -(30 * A) ≤ f.2.2) (hu : f.2.2 ≤ 30 * A) :
      0 < ((A : ℂ) - (f.2.2 : ℂ) * ε).re := by
    simp only [sub_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero]
    linarith [mul_lt_of_bound hε hA hl hu]
  cases dotted
  · rcases h1 with ⟨h0, hl, hu⟩ | ⟨h0, hl, hu⟩
    · refine Or.inr ⟨rfl, -f.2.2, by omega, by omega, ?_⟩
      simp [base, h0]
    · left
      simpa only [base, Bool.false_eq_true, ↓reduceIte, add_zero] using hpos h0 hl hu
  · left
    simpa only [base, ↓reduceIte] using hpos h2 h3 h4

theorem reGt_neg_one (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    M.sector.ReGt (fun _ => M.nu dotted) i3PhysDim (-1) ε := by
  intro T ps hps k
  rcases M.leafS_re dotted hε hps k with h | ⟨_, c, hc, hc', h⟩
  · linarith
  · rw [h]
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
    have h1 : (0 : ℝ) < c := by exact_mod_cast hc
    have h2 : (c : ℝ) ≤ 4 := by exact_mod_cast hc'
    nlinarith [(abs_lt.mp hε).1]

theorem reGt_zero (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dotted = true ∨ 0 < ε.re) :
    M.sector.ReGt (fun _ => M.nu dotted) i3PhysDim 0 ε := by
  intro T ps hps k
  rcases M.leafS_re dotted hε hps k with h | ⟨hd, c, hc, _, h⟩
  · exact h
  · rw [h]
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
    have h1 : (0 : ℝ) < c := by exact_mod_cast hc
    exact mul_pos h1 (hε'.resolve_left (by simp [hd]))

theorem leafS_ne (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) (hε' : dotted = true ∨ ε ≠ 0)
    {T : Finset (Fin 6)} {ps : List (Fin 6 × Fin 6)} (hps : ps ∈ (M.sector.tree T).paths)
    (k : Fin 6) (j : ℕ) :
    M.sector.leafS T ps (fun _ => M.nu dotted) i3PhysDim ε k + j ≠ 0 := by
  intro h0
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hre := congrArg Complex.re h0
  simp only [add_re, natCast_re, zero_re] at hre
  rcases M.leafS_re dotted hε hps k with h | ⟨hd, c, hc, hc', h⟩
  · linarith
  · have h1 : (0 : ℝ) < c := by exact_mod_cast hc
    have h2 : (c : ℝ) ≤ 4 := by exact_mod_cast hc'
    rw [h] at hre h0
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at hre
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp only [Nat.cast_zero, add_zero, mul_eq_zero, Int.cast_eq_zero] at h0
      exact h0.elim (by omega) (hε'.resolve_left (by simp [hd]))
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj'
      nlinarith [(abs_lt.mp hε).1]

/-- **Convergence.** The Lee–Pomeransky integral converges absolutely for `0 < re ε < 1/40`, and
with the squared line for `|re ε| < 1/40`. -/
theorem lpConvergent (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dotted = true ∨ 0 < ε.re) :
    LPConvergent (fun x => M.G.eval x) (M.nu dotted) (4 - 2 * ε) := by
  have h := M.sector.lpConvergent_of_re (ν := fun _ => M.nu dotted) (l := ε)
    differentiable_i3PhysDim (M.reGt_zero dotted hε hε')
  exact h

/-- **The value.** Where the Lee–Pomeransky integral converges, `lp` is this integral. -/
theorem lp_eq_integral (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dotted = true ∨ 0 < ε.re) :
    M.lp dotted ε = lpIntegral (fun x => M.G.eval x) (M.nu dotted) (4 - 2 * ε) := by
  have h := M.sector.lpIntegral_eq_lpCont 1 (ν := fun _ => M.nu dotted) (l := ε)
    differentiable_i3PhysDim (M.reGt_zero dotted hε hε')
  exact h.symm

/-- **Continuation.** `lp` is analytic on `0 < |re ε| < 1/40` and at nonreal `ε`, and with the
squared line on `|re ε| < 1/40`. -/
theorem analyticAt_lp (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40)
    (hε' : dotted = true ∨ ε ≠ 0) : AnalyticAt ℂ (M.lp dotted) ε :=
  M.sector.analyticAt_lpCont 1 (ν := fun _ => M.nu dotted) (fun _ => differentiable_const _)
    differentiable_i3PhysDim
    (by simpa only [Nat.cast_one] using M.reGt_neg_one dotted hε)
    fun _ _ hps k j => M.leafS_ne dotted hε hε' hps k j

theorem meromorphicAt_lp (dotted : Bool) {ε : ℂ} (hε : |ε.re| < 1 / 40) :
    MeromorphicAt (M.lp dotted) ε :=
  M.sector.meromorphicAt_lpCont 1 (ν := fun _ => M.nu dotted) (fun _ => differentiable_const _)
    differentiable_i3PhysDim
    (by simpa only [Nat.cast_one] using M.reGt_neg_one dotted hε)

/-! ### The LR96 normalization -/

/-- The six-line integral in the LR96 normalization: with `|ν|` the sum of the powers (`6`, or
`7` with the squared line), `π^(3ε) Γ(d/2) / Γ(2d - |ν|)` times the Lee–Pomeransky integral. -/
noncomputable def lr96 (dotted : Bool) (ε : ℂ) : ℂ :=
  lr96LoopFactor (4 - 2 * ε) ^ 3 *
    (Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - if dotted then 7 else 6) * M.lp dotted ε)

/-- The master `lr96 / C(ε)`. -/
noncomputable def master (dotted : Bool) (ε : ℂ) : ℂ := M.lr96 dotted ε / lr96C ε

private theorem analyticAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  refine DifferentiableOn.analyticAt (s := {z | 0 < z.re}) (fun w hw => ?_)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  refine (differentiableAt_Gamma w fun m hm => ?_).differentiableWithinAt
  have h := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at h
  have h1 : 0 < w.re := hw
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The master is analytic on `0 < ‖ε‖ < 1/40`, and with the squared line on `‖ε‖ < 1/40`. -/
theorem analyticAt_master (dotted : Bool) {ε : ℂ} (hε : ‖ε‖ < 1 / 40)
    (hε' : dotted = true ∨ ε ≠ 0) : AnalyticAt ℂ (M.master dotted) ε := by
  have hr := (abs_re_le_norm ε).trans_lt hε
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hr
  have h1 : AnalyticAt ℂ (fun z : ℂ => Gamma ((4 - 2 * z) / 2)) ε :=
    (analyticAt_Gamma_of_re_pos (by simp; linarith)).comp_of_eq
      (g := Gamma) (f := fun z : ℂ => (4 - 2 * z) / 2) (by fun_prop) rfl
  have hp : 0 < (2 * (4 - 2 * ε) - if dotted then 7 else 6 : ℂ).re := by
    cases dotted <;> simp <;> linarith
  have h2 : AnalyticAt ℂ (fun z : ℂ => Gamma (2 * (4 - 2 * z) - if dotted then 7 else 6)) ε :=
    (analyticAt_Gamma_of_re_pos hp).comp_of_eq
      (g := Gamma) (f := fun z : ℂ => 2 * (4 - 2 * z) - if dotted then 7 else 6) (by fun_prop) rfl
  have hq : 0 < (1 + ε).re := by simp; linarith
  have h3 : AnalyticAt ℂ (fun z : ℂ => Gamma (1 + z)) ε :=
    (analyticAt_Gamma_of_re_pos hq).comp_of_eq (g := Gamma) (f := fun z : ℂ => 1 + z)
      (by fun_prop) rfl
  have hpi : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ z) ε :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).analyticAt ε
  have hd : ((Real.pi : ℂ) ^ ε * Gamma (1 + ε)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero (cpow_ne_zero_iff.mpr
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) (Gamma_ne_zero_of_re_pos hq))
  have H := ((hpi.fun_pow 3).fun_mul ((h1.fun_div h2 (Gamma_ne_zero_of_re_pos hp)).fun_mul
    (M.analyticAt_lp dotted hr hε'))).fun_div ((hpi.fun_mul h3).fun_pow 3) hd
  have he : M.master dotted = fun z => ((Real.pi : ℂ) ^ z) ^ 3 *
      (Gamma ((4 - 2 * z) / 2) / Gamma (2 * (4 - 2 * z) - if dotted then 7 else 6) *
        M.lp dotted z) / ((Real.pi : ℂ) ^ z * Gamma (1 + z)) ^ 3 := by
    funext z
    rw [master, lr96, lr96C, lr96LoopFactor_four_sub]
  rw [he]
  exact H

/-- The factors `π^ε` cancel in the master. -/
theorem master_eq (dotted : Bool) (ε : ℂ) :
    M.master dotted ε = Gamma ((4 - 2 * ε) / 2) /
      Gamma (2 * (4 - 2 * ε) - if dotted then 7 else 6) * M.lp dotted ε / Gamma (1 + ε) ^ 3 := by
  simp only [master, lr96, lr96C, lr96LoopFactor_four_sub, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))))

end SetESixLine

end QED.ThreeLoopE
