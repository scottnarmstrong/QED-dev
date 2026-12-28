/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineSlope
public import QED.DimReg.GaussCert.PowerBound
import QED.DimReg.GaussSub
import QED.DimReg.WeightPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The limit of a label at the dimension `4` as an integral over parameters

A family of lines on the mass shell has the constants `a i + b i T`. Here a label without
numerators is given by a list `f` of its lines, in any order.

* `lineDens P k f ν d`: the integrand at `T = 0`, with real powers `ν` in the dimension `d`;
* `Conv0`: sufficient conditions for its integral to converge at `d = 4`;
  `Conv0.integrable_near`: then it converges for all `d` near `4`;
* `tendsto_packVal`: **the limit of the label for `d → 4`** is the integral of
  `exp (-T X) * lineDens P k f n 4`, where `X` is the sum of `b i x i`. The integral with the
  smaller powers `ν` has to converge, where only lines with `b i ≠ 0` have a smaller power.
-/

public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal QED.DimReg.ThreeLoop QED.DimReg.LineCone
open QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt idx)

namespace QED.FourLoop.LoopA

variable {P : Prob} {k : ℕ} {D : ℤ} {m : ℕ} {f : Fin m ↪ Fin (P.sec k).N} {ν : Fin m → ℝ}
  {d : ℝ}

/-- **The condition on the signs at `T = 0`**, if each line has only one of the two constants. -/
theorem signs_zero (h : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0) :
    Signs (P.vecs k) (P.masses k 0) := by
  have h1 := signs_of_check h.den (length_tab (P.sec k) P.L 0 D) h.signs (m := P.masses k 0)
    (fun i => by
      have hD : (0 : ℝ) < D := by exact_mod_cast h.den
      simp only [Sec.tab, Var.row, Prob.masses_eq]
      push_cast
      rw [mul_zero, add_zero, add_zero, mul_div_cancel_right₀ _ hD.ne'])
    fun i hp hpos => by
      refine .inl ?_
      rw [Prob.masses_eq, mul_zero, add_zero] at hpos
      have ha : ((P.sec k).var i).a ≠ 0 := fun h0 => by simp [h0] at hpos
      simp only [Sec.tab, Var.row, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨(hab i).resolve_left ha, hp, ha⟩
  rwa [funext rowU_tab] at h1

/-- The integrand at `T = 0` with real powers `ν` in the dimension `d`. -/
@[expose] noncomputable def lineDens (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N)
    (ν : Fin m → ℝ) (d : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (ν i - 1)) *
    ((P.sec k).form P.L 0).gauss d (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x)

/-- **Sufficient conditions of convergence** at `T = 0` and `d = 4`. -/
structure Conv0 (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (ν : Fin m → ℝ) : Prop where
  base : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b
  bounds : StrictBounds (loopPart (P.vecs k ∘ f))
    (IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f)) (IsElectron (P.vecs k ∘ f)) ν 2

/-- The conditions on the lines at `T = 0`. -/
theorem onShell_zero (h : P.Shell k 0 D) (f : Fin m ↪ Fin (P.sec k).N) :
    OnShell (P.vecs k ∘ f) (P.masses k 0 ∘ f) := (h.shell.onShell le_rfl).comp f

/-- The determinant is positive. -/
theorem det_pos_zero (h : P.Shell k 0 D) (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) : 0 < (loopBlock (((P.sec k).form P.L 0).Q
      (mellinZeroExtend (f.trans (P.sec k).lines) x))).det :=
  det_loopBlock_pos (u := P.vecs k ∘ f) (fun i => h.shell.form_eq (f i)) hb (mem_orth.1 hx)

theorem lineDens_nonneg (h : P.Shell k 0 D) (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    (ν : Fin m → ℝ) (d : ℝ) {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    0 ≤ lineDens P k f ν d x :=
  mul_nonneg (prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _)
    (mul_nonneg (Real.rpow_nonneg (det_pos_zero h hb hx).le _) (Real.exp_pos _).le)

/-- **The integral converges for all `d` near `4`.** -/
theorem Conv0.integrable_near (hc : Conv0 P k f ν) (h : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, |d - 4| ≤ δ → IntegrableOn (lineDens P k f ν d) (orth (Fin m)) := by
  have ho := onShell_zero h f
  have hs : Signs (P.vecs k ∘ f) (P.masses k 0 ∘ f) := (signs_zero h hab).comp f.injective
  let A : ((P.sec k).form P.L 0).Family (f.trans (P.sec k).lines) (-1) :=
    ho.family hs ((P.sec k).form_symm P.L 0) (fun i => h.shell.form_eq (f i)) hc.base
      (hc.bounds.nonSplit hc.base)
  have h1 : Tendsto (fun d : ℝ => (ν, d / 2)) (𝓝 4) (𝓝 (ν, 2)) := by
    have h2 : Continuous fun d : ℝ => (ν, d / 2) := by fun_prop
    have h3 := h2.tendsto 4
    norm_num at h3
    exact h3
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
    ((h1.eventually (hc.bounds.eventually two_pos)).and (lt_mem_nhds (by norm_num : (0 : ℝ) < 4)))
  refine ⟨δ / 2, half_pos hδ, fun d hd => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (y := d) (by rw [Real.dist_eq]; linarith)
  obtain ⟨r, hr⟩ := StrictBounds.exists_rowsPos (ho.kinds hs) hc.base (half_pos h4) h3
    (F := A.W.F) rfl rfl
  exact A.integrable_of_rows h4.le hr

theorem Conv0.integrable (hc : Conv0 P k f ν) (h : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0) :
    IntegrableOn (lineDens P k f ν 4) (orth (Fin m)) := by
  obtain ⟨δ, hδ, h1⟩ := hc.integrable_near h hab
  exact h1 4 (by simpa using hδ.le)

/-! ### The dependence on the mass -/

/-- The sum of the parameters of the lines whose constant is `T`. -/
@[expose] noncomputable def massSum (P : Prob) (k : ℕ) (f : Fin m ↪ Fin (P.sec k).N)
    (x : Fin m → ℝ) : ℝ := ∑ i, (((P.sec k).var (f i)).b : ℝ) * x i

theorem measurable_massSum : Measurable (massSum P k f) := by
  unfold massSum
  fun_prop

theorem coef_nonneg (h : P.Shell k 0 D) (i : Fin (P.sec k).N) :
    (0 : ℝ) ≤ ((P.sec k).var i).b := by
  have h1 := h.shell.line i
  simp only [Var.isLine, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact_mod_cast h1.2.2.1

theorem massSum_nonneg (h : P.Shell k 0 D) {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    0 ≤ massSum P k f x :=
  sum_nonneg fun i _ => mul_nonneg (coef_nonneg h (f i)) (mem_orth.1 hx i).le

/-- The integrand at the mass `T`. -/
theorem gauss_mass (T d : ℝ) (x : Fin m → ℝ) :
    ((P.sec k).form P.L T).gauss d (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x) =
      Real.exp (-(T * massSum P k f x)) *
        ((P.sec k).form P.L 0).gauss d (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x) := by
  have h1 : ∀ y, ((P.sec k).form P.L T).Q y = ((P.sec k).form P.L 0).Q y := fun _ => rfl
  have h2 : ∑ h, mellinZeroExtend (f.trans (P.sec k).lines) x h * ((P.sec k).form P.L T).m h =
      ∑ h, mellinZeroExtend (f.trans (P.sec k).lines) x h * ((P.sec k).form P.L 0).m h +
        T * massSum P k f x := by
    rw [sum_extend_mul, sum_extend_mul, massSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change x i * (((P.sec k).var (f i)).a + ((P.sec k).var (f i)).b * T) =
      x i * (((P.sec k).var (f i)).a + ((P.sec k).var (f i)).b * 0) + _
    ring
  rw [gauss, gauss, h1, h2, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The product of powers with the exponential function is bounded. -/
theorem exists_prod_mul_exp_le (h : P.Shell k 0 D) {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqb : ∀ i, q i ≠ 0 → ((P.sec k).var (f i)).b ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ orth (Fin m),
      (∏ i, x i ^ q i) * Real.exp (-(T * massSum P k f x)) ≤ C := by
  have h1 (i : Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
      y ^ q i * Real.exp (-(T * (((P.sec k).var (f i)).b * y))) ≤ C := by
    have hb := coef_nonneg h (f i)
    by_cases hi : q i = 0
    · refine ⟨1, zero_le_one, fun y hy => ?_⟩
      rw [hi, Real.rpow_zero, one_mul]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    · have hb' : (0 : ℝ) < ((P.sec k).var (f i)).b :=
        hb.lt_of_ne fun h0 => hqb i hi (by exact_mod_cast h0.symm)
      obtain ⟨C, hC, h2⟩ := rpow_mul_exp_neg_le (q i) (hq i)
      have hTb : 0 < T * ((P.sec k).var (f i)).b := mul_pos hT hb'
      refine ⟨C / (T * ((P.sec k).var (f i)).b) ^ q i, by positivity, fun y hy => ?_⟩
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hTb _)]
      have h3 := h2 (T * ((P.sec k).var (f i)).b * y) (by positivity)
      rw [Real.mul_rpow hTb.le hy.le, mul_assoc T] at h3
      linarith
  choose C hC h2 using h1
  refine ⟨∏ i, C i, prod_nonneg fun i _ => hC i, fun x hx => ?_⟩
  have h3 : Real.exp (-(T * massSum P k f x)) =
      ∏ i, Real.exp (-(T * (((P.sec k).var (f i)).b * x i))) := by
    rw [← Real.exp_sum, massSum, mul_sum, sum_neg_distrib]
  rw [h3, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.rpow_nonneg (mem_orth.1 hx i).le _)
    (Real.exp_pos _).le) fun i _ => h2 i _ (mem_orth.1 hx i)

/-! ### The label -/

/-- **A packed label and its lines**: `κ` belongs to the family `k` with `K` variables, the lines
`f` are those with positive powers, and all other powers are `0`. -/
structure IsLabel (P : Prob) (K k κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N) : Prop where
  fam : κ / 16 ^ K = k
  pos : ∀ i, 7 ≤ dgt κ (f i)
  off : ∀ b < K, (∀ i, (f i : ℕ) ≠ b) → dgt κ b = 6

/-- The powers of the lines. -/
@[expose] noncomputable def powers (κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (i : Fin m) : ℝ :=
  (dgt κ (f i) : ℝ) - 6

/-- The factor of the label: the inverse of the product of the factorials. -/
@[expose] noncomputable def labFac (κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N) : ℝ :=
  ∏ i, ((dgt κ (f i) - 7).factorial : ℝ)⁻¹

theorem labFac_nonneg (κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N) : 0 ≤ labFac κ f :=
  prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)

variable {K κ : ℕ}

theorem prod_powers_eq (κ : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (ν : Fin m → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ orth (Fin m)) : ∏ i, x i ^ ((idx (P.sec k).K κ ((P.sec k).lines (f i)) - 1 : ℤ)) =
      (∏ i, x i ^ (powers κ f i - ν i)) * ∏ i, x i ^ (ν i - 1) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (mem_orth.1 hx i), ← Real.rpow_intCast]
  congr 1
  change (((dgt κ (f i) : ℤ) - 6 - 1 : ℤ) : ℝ) = _
  rw [powers]
  push_cast
  ring

/-- **The value of a label in a dimension near `4`** as an integral. -/
theorem IsLabel.packVal_eq (hκ : IsLabel P K k κ f) (h : P.Shell k 0 D) (hK : (P.sec k).K = K)
    (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b) {T : ℝ} (hT : 0 < T) (hd : Irr d)
    (hd0 : 0 < d) (hi : IntegrableOn (fun x => Real.exp (-(T * massSum P k f x)) *
      lineDens P k f (powers κ f) d x) (orth (Fin m))) :
    P.packVal K d T κ = ((labFac κ f * ∫ x in orth (Fin m),
      Real.exp (-(T * massSum P k f x)) * lineDens P k f (powers κ f) d x : ℝ) : ℂ) := by
  subst hK
  let S := P.sec k
  let g : Fin m ↪ Fin (S.N + S.M) := f.trans S.lines
  let n : Fin (S.N + S.M) → ℤ := idx _ κ
  let E := S.form P.L T
  have hn (i : Fin m) : n (g i) = (dgt κ (f i) : ℤ) - 6 := rfl
  have hn1 (i : Fin m) : 1 ≤ n (g i) := by have := hκ.pos i; rw [hn]; omega
  have hoff : ∀ b ∉ Set.range g, n b = 0 := fun b hb => by
    have h7 := hκ.off b b.2 fun i hi => hb ⟨i, Fin.ext hi⟩
    change (dgt κ b : ℤ) - 6 = 0
    rw [h7]
    rfl
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_orth
  have hg (x : Fin m → ℝ) (hx : x ∈ orth (Fin m)) :
      (∏ i, x i ^ (n (g i) - 1)) * E.gauss d (-1) (mellinZeroExtend g x) =
        Real.exp (-(T * massSum P k f x)) * lineDens P k f (powers κ f) d x := by
    have h1 := prod_powers_eq κ f (powers κ f) hx
    simp only [sub_self, Real.rpow_zero, prod_const_one, one_mul] at h1
    have h2 := gauss_mass (P := P) (k := k) (f := f) T d x
    change _ * E.gauss d (-1) (mellinZeroExtend g x) = _
    rw [show E.gauss d (-1) (mellinZeroExtend g x) = _ from h2, lineDens, ← h1]
    exact mul_left_comm _ _ _
  have hr : Set.range g ⊆ Set.range S.lines := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨hL, hV⟩ := h.fine hd (t := T) (by simpa using hT)
  rw [h.sq T] at hL hV
  have hL' : E.Lines g (-1) := OnShell.lines (E := E) (g := g) (u := P.vecs k ∘ f)
    ((h.shell.onShell hT.le).comp f) (S.form_symm P.L T) (fun i => h.shell.form_eq (f i)) hb (-1)
  have hsub {n' : Fin (S.N + S.M) → ℤ} (hn' : Off g n') {z : ℂ}
      (h7 : E.IsVal S.lines d (-1) n' z) : E.IsVal g d (-1) n' z := h7.sub hd0 hL' hn' hL hr
  have hV' : E.Valued g d (-1) := fun n' hn' => by
    obtain ⟨z, h7⟩ := hV n' fun b hb => hn' b fun h => hb (hr h)
    exact ⟨z, hsub hn' h7⟩
  have hog : Off g n := fun b hb => (hoff b hb).le
  have hoS : Off S.lines n := fun b hb => (hoff b fun h => hb (hr h)).le
  have h7 := hV'.val_eq_integral hn1 hoff (hi.congr_fun (fun x hx => (hg x hx).symm) hO)
  rw [setIntegral_congr_fun hO fun x hx => hg x hx] at h7
  have h8 : ∏ i, (Real.Gamma (n (g i)))⁻¹ = labFac κ f := by
    refine prod_congr rfl fun i _ => ?_
    have h9 := hκ.pos i
    have h10 : ((n (g i) : ℤ) : ℝ) = ((dgt κ (f i) - 7 : ℕ) : ℝ) + 1 := by
      rw [hn, Nat.cast_sub h9]
      push_cast
      ring
    rw [h10, Real.Gamma_nat_eq_factorial]
  rw [h8] at h7
  rw [P.packVal_eq rfl hκ.fam, Prob.val, h.sq T]
  exact ((hsub hog (hV.isVal hoS)).val_eq hog).symm.trans h7

/-- The integrand of the label is at most a constant times that with the powers `ν`. -/
theorem lineDens_le (h : P.Shell k 0 D) (hb : ∃ b, IsBase (loopPart (P.vecs k ∘ f)) b)
    {n : Fin m → ℝ} {C : ℝ} {T : ℝ} {x : Fin m → ℝ} (hx : x ∈ orth (Fin m))
    (hC : (∏ i, x i ^ (n i - ν i)) * Real.exp (-(T * massSum P k f x)) ≤ C) (hC0 : 0 ≤ C)
    {d₁ d₂ : ℝ} (h1 : d₁ ≤ d) (h2 : d ≤ d₂) :
    Real.exp (-(T * massSum P k f x)) * lineDens P k f n d x ≤
      C * (lineDens P k f ν d₁ x + lineDens P k f ν d₂ x) := by
  have hU := det_pos_zero h hb hx
  have h3 : ((P.sec k).form P.L 0).gauss d (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x) ≤
      ((P.sec k).form P.L 0).gauss d₁ (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x) +
        ((P.sec k).form P.L 0).gauss d₂ (-1) (mellinZeroExtend (f.trans (P.sec k).lines) x) := by
    simp only [gauss, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (LineCont.WeightFamily.Params.rpow_le_add hU (s₁ := -d₂ / 2) (s₂ := -d₁ / 2)
      (by linarith) (by linarith)).trans_eq (add_comm _ _)
  have h4 : ∏ i, x i ^ (n i - 1) = (∏ i, x i ^ (n i - ν i)) * ∏ i, x i ^ (ν i - 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (mem_orth.1 hx i)]
    congr 1
    ring
  have h5 : 0 ≤ ∏ i, x i ^ (ν i - 1) :=
    prod_nonneg fun i _ => Real.rpow_nonneg (mem_orth.1 hx i).le _
  have h6 : 0 ≤ ((P.sec k).form P.L 0).gauss d (-1)
      (mellinZeroExtend (f.trans (P.sec k).lines) x) :=
    mul_nonneg (Real.rpow_nonneg hU.le _) (Real.exp_pos _).le
  rw [lineDens, h4]
  calc _ = ((∏ i, x i ^ (n i - ν i)) * Real.exp (-(T * massSum P k f x))) *
        ((∏ i, x i ^ (ν i - 1)) * ((P.sec k).form P.L 0).gauss d (-1)
          (mellinZeroExtend (f.trans (P.sec k).lines) x)) := by ring
    _ ≤ C * ((∏ i, x i ^ (ν i - 1)) * ((P.sec k).form P.L 0).gauss d (-1)
          (mellinZeroExtend (f.trans (P.sec k).lines) x)) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg h5 h6)
    _ ≤ _ := by
        rw [lineDens, lineDens, ← mul_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h5) hC0

theorem measurable_lineDens (ν : Fin m → ℝ) (d : ℝ) : Measurable (lineDens P k f ν d) := by
  have h1 := (continuous_det_extend ((P.sec k).form P.L 0) (f.trans (P.sec k).lines)).measurable
  have h2 : Measurable fun x : Fin m → ℝ =>
      mellinZeroExtend (f.trans (P.sec k).lines) x := by
    refine Measurable.of_eval fun h => ?_
    by_cases hh : h ∈ Set.range (f.trans (P.sec k).lines)
    · obtain ⟨i, rfl⟩ := hh
      simp only [mellinZeroExtend_apply]
      exact measurable_pi_apply i
    · simp only [mellinZeroExtend_off _ _ hh]
      exact measurable_const
  have h3 (i j) : Measurable fun x : Fin m → ℝ => ((P.sec k).form P.L 0).Q
      (mellinZeroExtend (f.trans (P.sec k).lines) x) i j := by
    simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h4 (i j) : Measurable fun x : Fin m → ℝ => (loopBlock (((P.sec k).form P.L 0).Q
      (mellinZeroExtend (f.trans (P.sec k).lines) x)))⁻¹ i j := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    refine h1.inv.mul ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply, loopBlock]
    refine Finset.measurable_sum _ fun σ _ => Measurable.const_smul ?_ _
    refine Finset.measurable_prod _ fun a _ => ?_
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply]
    split
    · exact measurable_const
    · exact h3 _ _
  have h5 : Measurable fun x : Fin m → ℝ => schur (((P.sec k).form P.L 0).Q
      (mellinZeroExtend (f.trans (P.sec k).lines) x)) := by
    simp only [schur, dotProduct, mulVec]
    exact (h3 _ _).sub (Finset.measurable_sum _ fun i _ => (h3 _ _).mul
      (Finset.measurable_sum _ fun j _ => (h4 i j).mul (h3 _ _)))
  unfold lineDens gauss
  fun_prop

/-- **The limit of a label for `d → 4`**, as an integral over the parameters. -/
theorem IsLabel.tendsto_packVal (hκ : IsLabel P K k κ f) (h : P.Shell k 0 D)
    (hab : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = 0 ∨ ((P.sec k).var i).b = 0)
    (hK : (P.sec k).K = K) (hc : Conv0 P k f ν) (hν : ∀ i, ν i ≤ powers κ f i)
    (hνb : ∀ i, ν i ≠ powers κ f i → ((P.sec k).var (f i)).b ≠ 0) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun d => P.packVal K d T κ) l (𝓝 ((labFac κ f * ∫ x in orth (Fin m),
      Real.exp (-(T * massSum P k f x)) * lineDens P k f (powers κ f) 4 x : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, h1⟩ := hc.integrable_near h hab
  obtain ⟨C, hC, h2⟩ := exists_prod_mul_exp_le (f := f) h (q := fun i => powers κ f i - ν i)
    (fun i => sub_nonneg.2 (hν i)) (fun i hi => hνb i fun h => hi (by rw [h, sub_self])) hT
  have hO : MeasurableSet (orth (Fin m)) := measurableSet_orth
  have hg := ((h1 (4 - δ) (by simp [abs_of_pos hδ])).add
    (h1 (4 + δ) (by simp [abs_of_pos hδ]))).const_mul C
  have hm (d : ℝ) : AEStronglyMeasurable (fun x => Real.exp (-(T * massSum P k f x)) *
      lineDens P k f (powers κ f) d x) (volume.restrict (orth (Fin m))) := by
    have h3 := measurable_lineDens (P := P) (k := k) (f := f) (powers κ f) d
    have h4 := measurable_massSum (P := P) (k := k) (f := f)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hle (d : ℝ) (hd : |d - 4| ≤ δ) : ∀ᵐ x ∂volume.restrict (orth (Fin m)),
      ‖Real.exp (-(T * massSum P k f x)) * lineDens P k f (powers κ f) d x‖ ≤
        C * (lineDens P k f ν (4 - δ) x + lineDens P k f ν (4 + δ) x) := by
    filter_upwards [ae_restrict_mem hO] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lineDens_nonneg h hc.base _ _ hx))]
    exact lineDens_le h hc.base hx (h2 x hx) hC (by linarith [(abs_le.1 hd).1])
      (by linarith [(abs_le.1 hd).2])
  have hnear : ∀ᶠ d : ℝ in l, |d - 4| ≤ δ ∧ 0 < d := by
    refine Filter.Eventually.filter_mono hl (Filter.Eventually.and ?_ (lt_mem_nhds (by norm_num)))
    filter_upwards [Metric.closedBall_mem_nhds (4 : ℝ) hδ] with d hd
    rwa [Metric.mem_closedBall, Real.dist_eq] at hd
  have h3 : Tendsto (fun d => ∫ x in orth (Fin m), Real.exp (-(T * massSum P k f x)) *
      lineDens P k f (powers κ f) d x) l (𝓝 (∫ x in orth (Fin m),
        Real.exp (-(T * massSum P k f x)) * lineDens P k f (powers κ f) 4 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm)
      (hnear.mono fun d hd => hle d hd.1) hg ?_
    filter_upwards [ae_restrict_mem hO] with x hx
    refine Tendsto.mono_left ?_ hl
    have hU := det_pos_zero h hc.base hx
    have h4 : Continuous fun d : ℝ => Real.exp (-(T * massSum P k f x)) *
        lineDens P k f (powers κ f) d x := by
      unfold lineDens gauss
      refine continuous_const.mul (continuous_const.mul (Continuous.mul ?_ continuous_const))
      exact continuous_const.rpow (by fun_prop) fun d => Or.inl hU.ne'
    exact h4.tendsto 4
  refine ((Complex.continuous_ofReal.tendsto _).comp (h3.const_mul (labFac κ f))).congr' ?_
  filter_upwards [hnear, hi] with d hd hdI
  exact (hκ.packVal_eq h hK hc.base hT hdI hd.2 (Integrable.mono' hg (hm d) (hle d hd.1))).symm

end QED.FourLoop.LoopA

end
