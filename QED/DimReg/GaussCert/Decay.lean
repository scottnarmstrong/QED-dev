/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.MassSlope
public import QED.DimReg.GaussCert.Pole
public import Mathlib.Order.Filter.Curry
import QED.DimReg.FacetConv
import QED.DimReg.InsSmooth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Decay of convergent labels for a large mass

`decayOk` checks that the Schwinger integral of a label without numerators converges absolutely in
four dimensions, and that one of its lines has a constant that grows with the parameter `t`. Then
the value is the integral of a positive function that decreases in `t`, for all irrational `d`
close to `4` (`Tame`), and it tends to zero for `t → ∞`, uniformly in `d`.

The integrand is `∏ xᵢ ^ (nᵢ - 1) / Γ(nᵢ) U ^ (-d/2) exp (-Φ/U)`. The exponential is smaller than
a constant times `(1 + Φ/U) ^ (-d/2-r)`, so the integrand is dominated by
`∏ xᵢ ^ (nᵢ - 1) U ^ r (U + Φ) ^ (-d/2-r)`. This is a sum of integrands to which the criterion of
the slacks applies.

`Tame.mul_decay`: if a tame function has a tame negative derivative, then `t` times the derivative
tends to zero too.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.LineCont QED.DimReg.Sector Matrix Set Filter Topology
open Asymptotics QED.DimReg.LineCont.FacetPole MeasureTheory
open QED.DimReg.ThreeLoop (mellinZeroExtend mellinZeroExtend_apply mellinZeroExtend_off)
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.DilVal (orth mem_orth HasVal)

namespace QED.DimReg.GaussCert

/-! ### Tame functions -/

/-- **A function that is positive and decreasing in `t` and tends to zero**, uniformly for the
irrational `d` with `|d - 4| < δ`. -/
structure TameOn (δ : ℝ) (M : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℂ) : Prop where
  pos : 0 < δ
  eq : ∀ d : ℝ, |d - 4| < δ → Irr d → ∀ t, 0 < t → f d t = (g d t : ℂ)
  nonneg : ∀ d : ℝ, |d - 4| < δ → Irr d → ∀ t, 0 < t → 0 ≤ g d t
  anti : ∀ d : ℝ, |d - 4| < δ → Irr d → ∀ t t', 0 < t → t ≤ t' → g d t' ≤ g d t
  le : ∀ d : ℝ, |d - 4| < δ → Irr d → ∀ t, 0 < t → g d t ≤ M t
  tendsto : Tendsto M atTop (𝓝 0)

/-- There are such `δ` and bounds. -/
def Tame (f : ℝ → ℝ → ℂ) : Prop := ∃ δ M g, TameOn δ M g f

/-- The irrational dimensions close to `4`. -/
def irrFour : Filter ℝ := 𝓝[{d : ℝ | Irr d}] 4

/-- First `d → 4`, then `t → ∞`: a property holds for all large `t`, if `d` is close to `4`, where
the distance may depend on `t`. The pairs are `(t, d)`. -/
def farFour : Filter (ℝ × ℝ) := atTop.curry irrFour

theorem eventually_farFour {p : ℝ → ℝ → Prop} :
    (∀ᶠ u in farFour, p u.1 u.2) ↔ ∀ᶠ t in atTop, ∀ᶠ d in irrFour, p t d :=
  eventually_curry_iff

/-- **The property used at the end**: the limit is zero. -/
def Fades (f : ℝ → ℝ → ℂ) : Prop := Tendsto (fun u : ℝ × ℝ => f u.2 u.1) farFour (𝓝 0)

theorem eventually_irrFour {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ d : ℝ in irrFour, |d - 4| < δ ∧ Irr d := by
  refine (eventually_nhdsWithin_of_eventually_nhds ?_).and self_mem_nhdsWithin
  filter_upwards [Metric.ball_mem_nhds (4 : ℝ) h] with d hd
  rwa [← Real.dist_eq]

/-- A property which holds for large `t` in a neighbourhood of `4`. -/
theorem eventually_far {δ : ℝ} (h : 0 < δ) {p : ℝ → ℝ → Prop} (hp : ∀ᶠ t in atTop, ∀ d : ℝ,
    |d - 4| < δ → Irr d → p t d) : ∀ᶠ u in farFour, p u.1 u.2 := by
  refine eventually_farFour.2 ?_
  filter_upwards [hp] with t ht
  filter_upwards [eventually_irrFour h] with d hd
  exact ht d hd.1 hd.2

theorem fades_of_le {δ : ℝ} (h : 0 < δ) {f : ℝ → ℝ → ℂ} (hf : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t : ℝ in atTop, ∀ d : ℝ, |d - 4| < δ → Irr d → ‖f d t‖ ≤ ε) : Fades f := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  refine eventually_far h (p := fun t d => dist (f d t) 0 < ε) ?_
  filter_upwards [hf _ (half_pos hε)] with t ht d hd hI
  rw [dist_zero_right]
  exact (ht d hd hI).trans_lt (half_lt_self hε)

variable {f h : ℝ → ℝ → ℂ}

theorem TameOn.norm_le {δ : ℝ} {M : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (H : TameOn δ M g f) {d t : ℝ}
    (hd : |d - 4| < δ) (hI : Irr d) (ht : 0 < t) : ‖f d t‖ ≤ M t := by
  rw [H.eq d hd hI t ht, Complex.norm_real, Real.norm_of_nonneg (H.nonneg d hd hI t ht)]
  exact H.le d hd hI t ht

theorem Tame.fades (H : Tame f) : Fades f := by
  obtain ⟨δ, M, g, H⟩ := H
  refine fades_of_le H.pos fun ε hε => ?_
  filter_upwards [H.tendsto.eventually_le_const hε, eventually_gt_atTop 0] with t h1 ht d hd hI
  exact (H.norm_le hd hI ht).trans h1

/-- A bounded factor. -/
theorem Fades.mul_bdd {c : ℝ → ℝ → ℂ} (hf : Fades f) {C : ℝ}
    (hc : ∀ᶠ u in farFour, ‖c u.2 u.1‖ ≤ C) : Fades fun d t => c d t * f d t := by
  have h1 : Tendsto (fun u : ℝ × ℝ => C * ‖f u.2 u.1‖) farFour (𝓝 0) := by
    simpa using hf.norm.const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hc] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

theorem Fades.add (hf : Fades f) (hh : Fades h) : Fades fun d t => f d t + h d t := by
  have h1 := Tendsto.add hf hh
  rw [add_zero] at h1
  exact h1

/-- A factor that depends only on `t` and has a limit. -/
theorem Fades.mul_coef {c : ℝ → ℝ} {a : ℝ} (hf : Fades f) (hc : Tendsto c atTop (𝓝 a)) :
    Fades fun d t => (c t : ℂ) * f d t := by
  refine hf.mul_bdd (c := fun _ t => (c t : ℂ)) (C := |a| + 1) ?_
  refine (eventually_farFour (p := fun t _ => ‖(c t : ℂ)‖ ≤ |a| + 1)).2 ?_
  filter_upwards [hc.abs.eventually_le_const (lt_add_one |a|)] with t ht
  exact .of_forall fun d => by rwa [Complex.norm_real]

/-- A factor that is continuous at `d = 4`, with bounded values there. -/
theorem Fades.mul_cont {c : ℝ → ℝ → ℂ} {C : ℝ} (hf : Fades f)
    (hc : ∀ᶠ t in atTop, ContinuousAt (fun d => c d t) 4 ∧ ‖c 4 t‖ ≤ C) :
    Fades fun d t => c d t * f d t := by
  refine hf.mul_bdd (C := C + 1) 
    ((eventually_farFour (p := fun t d => ‖c d t‖ ≤ C + 1)).2 ?_)
  filter_upwards [hc] with t ht
  exact eventually_nhdsWithin_of_eventually_nhds
    (ht.1.norm.eventually_le_const (ht.2.trans_lt (lt_add_one C)))

theorem Fades.congr' (hf : Fades f) (e : ∀ᶠ t in atTop, ∀ᶠ d in irrFour, f d t = h d t) :
    Fades h :=
  Tendsto.congr' ((eventually_farFour (p := fun t d => f d t = h d t)).2 e) hf

theorem eventually_irr_pos : ∀ᶠ d : ℝ in irrFour, Irr d ∧ 0 < d :=
  (eventually_irrFour four_pos).mono fun d h => ⟨h.2, by linarith [(abs_lt.1 h.1).1]⟩

theorem Tame.congr (hf : Tame f) (e : ∀ d t : ℝ, Irr d → 0 < d → 0 < t → h d t = f d t) :
    Tame h := by
  obtain ⟨δ, M, g, H⟩ := hf
  have h1 {d : ℝ} (hd : |d - 4| < min δ 4) : |d - 4| < δ ∧ 0 < d :=
    ⟨hd.trans_le (min_le_left _ _), by
      linarith [(abs_lt.1 (hd.trans_le (min_le_right _ _))).1]⟩
  exact ⟨min δ 4, M, g, lt_min H.pos four_pos,
    fun d hd hI t ht => (e d t hI (h1 hd).2 ht).trans (H.eq d (h1 hd).1 hI t ht),
    fun d hd => H.nonneg d (h1 hd).1, fun d hd => H.anti d (h1 hd).1,
    fun d hd => H.le d (h1 hd).1, H.tendsto⟩

theorem real_deriv {g : ℝ → ℝ} {F : ℝ → ℂ} {a t : ℝ} (h : HasDerivAt F a t) (ht : 0 < t)
    (e : ∀ s, 0 < s → F s = (g s : ℂ)) : HasDerivAt g a t := by
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp [e s hs]

/-- **Also `t` times the derivative of a tame function tends to zero**, if it is tame. -/
theorem Tame.mul_decay (hf : Tame f) (hh : Tame h) (hd : ∀ d t : ℝ, Irr d → 0 < d → 0 < t →
    HasDerivAt (f d) (-h d t) t) : Fades fun d t => t * h d t := by
  obtain ⟨δ, M, g, H⟩ := hf
  obtain ⟨δ', M', g', H'⟩ := hh
  refine fades_of_le (lt_min (lt_min H.pos H'.pos) one_pos) fun ε hε => ?_
  filter_upwards [(tendsto_id.atTop_div_const (two_pos (α := ℝ))).eventually
    (H.tendsto.eventually_le_const (half_pos hε)), eventually_gt_atTop 0] with t ht ht0 d hδ hI
  have hδ1 := hδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 := hδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hd0 : 0 < d := by linarith [(abs_lt.1 (hδ.trans_le (min_le_right _ _))).1]
  have ht2 : 0 < t / 2 := half_pos ht0
  have h5 := (H.le d hδ1 hI _ ht2).trans ht
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt (g d) (-g' d s) s := by
    refine real_deriv ?_ hs (H.eq d hδ1 hI)
    have h6 := hd d s hI hd0 hs
    rwa [H'.eq d hδ2 hI s hs, ← Complex.ofReal_neg] at h6
  obtain ⟨s, hs, h7⟩ := exists_hasDerivAt_eq_slope (g d) (fun s => -g' d s) (half_lt_self ht0)
    (fun s hs => (hD s (ht2.trans_le hs.1)).continuousAt.continuousWithinAt)
    fun s hs => hD s (ht2.trans hs.1)
  have h8 := H'.anti d hδ2 hI s t (ht2.trans hs.1) hs.2.le
  have h9 := H.nonneg d hδ1 hI t ht0
  have h10 := H'.nonneg d hδ2 hI t ht0
  rw [eq_div_iff (by linarith)] at h7
  rw [H'.eq d hδ2 hI t ht0, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ht0.le h10)]
  nlinarith

/-- **A function that vanishes at `t = 1` and has a tame derivative** grows more slowly than `t`. -/
theorem Tame.fades_div {L : ℝ → ℝ → ℂ} (hh : Tame h) (h1 : ∀ d : ℝ, Irr d → 0 < d → L d 1 = 0)
    (hd : ∀ d t : ℝ, Irr d → 0 < d → 0 < t → HasDerivAt (L d) (h d t) t) :
    Fades fun d t => (t : ℂ)⁻¹ * L d t := by
  obtain ⟨δ, M, g, H⟩ := hh
  refine fades_of_le (lt_min H.pos one_pos) fun ε hε => ?_
  obtain ⟨T₀, h2, h3⟩ := ((H.tendsto.eventually_le_const (half_pos hε)).and
    (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (2 * (M 1 * (T₀ - 1)) / ε)] with
    t ht ht' d hδ hI
  have hδ1 := hδ.trans_le (min_le_left _ _)
  have hd0 : 0 < d := by linarith [(abs_lt.1 (hδ.trans_le (min_le_right _ _))).1]
  have key (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : ‖L d b - L d a‖ ≤ M a * (b - a) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := h d) (fun s hs =>
      (hd d s hI hd0 (ha.trans_le hs.1)).hasDerivWithinAt) (fun s hs => ?_) b
        (right_mem_Icc.2 hab)
    have hs0 := ha.trans_le hs.1
    rw [H.eq d hδ1 hI s hs0, Complex.norm_real, Real.norm_of_nonneg (H.nonneg d hδ1 hI s hs0)]
    exact (H.anti d hδ1 hI a s ha hs.1).trans (H.le d hδ1 hI a ha)
  have h4 := key 1 T₀ one_pos h3
  have h5 := key T₀ t (one_pos.trans_le h3) ht
  rw [h1 d hI hd0, sub_zero] at h4
  have h6 : ‖L d t‖ ≤ M T₀ * (t - T₀) + M 1 * (T₀ - 1) := by
    calc _ = ‖(L d t - L d T₀) + L d T₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h5 h4)
  have ht0 : 0 < t := by linarith
  rw [div_le_iff₀ hε] at ht'
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← div_eq_inv_mul,
    div_le_iff₀ ht0]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 ht)]

/-! ### The check -/

variable {P : Prob} {k κ : ℕ} {E : List (List ℕ)} {U : List (List ℤ)}

/-- The check of the slacks after `r` raisings by exponents of the first polynomial, which are the
exponents of degree `L`. Each raising goes with two dimensions more. -/
def convR (N L : ℕ) (E : List (List ℕ)) (U : List (List ℤ)) : ℕ → (Fin N → ℤ) → ℕ → Bool
  | 0, n, j => U.all fun u => decide (1 ≤ slack4 N u n j)
  | r + 1, n, j => E.all fun a => decide (∑ i : Fin N, a.getD i 0 ≠ L) ||
      convR N L E U r (raise n a) (j + 1)

/-- **The check of decay** for the packed label `κ` in the sector `k`: the lines have positive
powers, there are no numerators, and the slacks are positive after `r` raisings. The external
square is constant, and the constants of the lines do not decrease with `t`. -/
def decayOk (P : Prob) (k : ℕ) (E : List (List ℕ)) (U : List (List ℤ)) (r κ : ℕ) : Bool :=
  decide (κ / 16 ^ 9 = k) &&
    (List.range (P.sec k).N).all (fun i => decide (7 ≤ dgt κ i)) &&
    (List.range (P.sec k).M).all (fun j => decide (dgt κ ((P.sec k).N + j) = 6)) &&
    convR (P.sec k).N P.L E U r (linePow (P.sec k).N κ) 0 &&
    decide (P.s₁ = 0) &&
    (List.range (P.sec k).N).all (fun i => decide (0 ≤ ((P.sec k).var i).b)) &&
    (List.range (P.sec k).N).any (fun i => decide (1 ≤ ((P.sec k).var i).b))

/-- The slacks are positive after `r` raisings, in the dimension `d + 2 j`. -/
def PosR (N L : ℕ) (E : List (List ℕ)) (U : List (List ℤ)) (d : ℝ) :
    ℕ → (Fin N → ℤ) → ℕ → Prop
  | 0, n, j => ∀ u ∈ U, 0 < ∑ i : Fin N, (u.getD i 0 : ℝ) * n i + (u.getD N 0 : ℝ) * (d / 2 + j)
  | r + 1, n, j => ∀ a ∈ E, ∑ i : Fin N, a.getD i 0 = L → PosR N L E U d r (raise n a) (j + 1)

theorem posR_of_convR {N L : ℕ} : ∀ {r : ℕ} {n : Fin N → ℤ} {j : ℕ},
    convR N L E U r n j = true → ∀ᶠ d in 𝓝 (4 : ℝ), PosR N L E U d r n j
  | 0, n, j, h => by
    simp only [convR, List.all_eq_true, decide_eq_true_eq] at h
    refine (eventually_all_finite U.finite_toSet).2 fun u hu => ?_
    refine ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_
    have h6 : (1 : ℝ) ≤ slack4 N u n j := by exact_mod_cast h u hu
    rw [slack4] at h6
    push_cast at h6
    norm_num at h6 ⊢
    linarith
  | r + 1, n, j, h => by
    simp only [convR, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine (eventually_all_finite E.finite_toSet).2 fun a ha => ?_
    by_cases hL : ∑ i : Fin N, a.getD i 0 = L
    · filter_upwards [posR_of_convR ((h a ha).resolve_left (not_not.2 hL))] with d hd _
      exact hd
    · exact .of_forall fun d h => absurd h hL

/-! ### Convergence -/

theorem exp_neg_le {p : ℝ} : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
    Real.exp (-y) ≤ C * (1 + y) ^ (-p) := by
  refine ⟨(⌈p⌉₊.factorial : ℝ) * Real.exp 1, by positivity, fun y hy => ?_⟩
  have h0 : 0 < 1 + y := by linarith
  have h1 : (1 + y) ^ p ≤ (1 + y) ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil p)
  have h2 := Real.pow_div_factorial_le_exp (1 + y) h0.le ⌈p⌉₊
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h2
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h0 _),
    Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos y)]
  linarith

section Family

variable {N : ℕ} {W : WeightFamily N} (S : W.Split)

/-- The integrals with powers of the first polynomial. -/
theorem integrable_split (hE : W.F.G.map Prod.fst = E) (hU : W.F.U = U) {d : ℝ} :
    ∀ {r : ℕ} {n : Fin N → ℤ} {j : ℕ}, PosR N S.l E U d r n j →
      IntegrableOn (fun x => (∏ i, x i ^ (n i - 1)) *
        (S.evU x ^ r * W.g x ^ (-(d / 2 + j + r)))) (orth (Fin N))
  | 0, n, j, h => by
    have h1 : LPConvergent W.g (fun i => (n i : ℂ)) ((d + 2 * j : ℝ) : ℂ) := by
      refine W.lpConvergent (FacetFamily.lpConvergent_of_slack _ fun u hu => ?_)
      rw [re_slack]
      have h2 := h u (hU ▸ hu)
      have h3 : (d + 2 * j) / 2 = d / 2 + j := by ring
      simpa only [Complex.ofReal_re, Complex.intCast_re, h3] using h2
    have h2 : IntegrableOn (fun x => ‖lpIntegrand W.g (fun i => (n i : ℂ))
      ((d + 2 * j : ℝ) : ℂ) x‖) (posOrthant N) := h1.norm
    refine h2.congr_fun (fun x hx => ?_) (measurableSet_posOrthant _)
    change ‖lpIntegrand _ _ _ x‖ = _
    rw [norm_lpIntegrand _ _ _ hx (W.g_pos hx)]
    simp only [Complex.intCast_re, Complex.ofReal_re, pow_zero, one_mul, Nat.cast_zero, add_zero]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    · congr 1
      ring
  | r + 1, n, j, h => by
    have h1 (l : NPoly) (hl : ∀ t ∈ l, t ∈ S.U) : IntegrableOn (fun x =>
        (∏ i, x i ^ (n i - 1)) * (wEval W.c l x * S.evU x ^ r *
          W.g x ^ (-(d / 2 + j + (r + 1 : ℕ))))) (orth (Fin N)) := by
      induction l with
      | nil => simp [wEval]
      | cons t l ih =>
        have h2 : t.1 ∈ E := hE ▸ List.mem_map_of_mem (S.mem_G_of_U (hl t List.mem_cons_self))
        have h3 := integrable_split hE hU (h t.1 h2
          (by simpa using S.degU t (hl t List.mem_cons_self)))
        have h6 : IntegrableOn _ (orth (Fin N)) :=
          (h3.const_mul (W.c t.1)).add (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))
        refine h6.congr_fun (fun x hx => ?_) (measurableSet_posOrthant _)
        have h4 : ∏ i, x i ^ (raise n t.1 i - 1) = (∏ i, x i ^ (n i - 1)) * mono t.1 x := by
          rw [mono, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [raise, add_sub_right_comm, zpow_add₀ (mem_orth.1 hx i).ne', zpow_natCast]
        have h5 : -(d / 2 + (j + 1 : ℕ) + r) = -(d / 2 + j + (r + 1 : ℕ)) := by push_cast; ring
        simp only [Pi.add_apply, h4, h5, wEval, List.map_cons, List.sum_cons]
        ring
    refine (h1 S.U fun _ h => h).congr_fun (fun x _ => ?_) (measurableSet_posOrthant _)
    simp only [WeightFamily.Split.evU, pow_succ]
    ring

/-- The Schwinger integral converges. -/
theorem integrable_psi (hE : W.F.G.map Prod.fst = E) (hU : W.F.U = U) {d : ℝ} {r : ℕ}
    {n : Fin N → ℤ} (h : PosR N S.l E U d r n 0) :
    IntegrableOn (fun x => (∏ i, x i ^ (n i - 1)) * S.psi d x) (orth (Fin N)) := by
  obtain ⟨C, -, hC⟩ := exp_neg_le (p := d / 2 + r)
  refine Integrable.mono' ((integrable_split S hE hU h).const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (S.continuousOn_psi d))
      (measurableSet_posOrthant _)
    exact continuousOn_finsetProd _ fun i _ x hx =>
      ((continuousAt_apply i x).zpow₀ _ (Or.inl (mem_orth.1 hx i).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem (measurableSet_posOrthant _)] with x hx
    have hx' : x ∈ orth (Fin N) := hx
    have h0 : 0 ≤ ∏ i, x i ^ (n i - 1) :=
      Finset.prod_nonneg fun i _ => zpow_nonneg (mem_orth.1 hx' i).le _
    have h1 := S.U_pos hx'
    have h2 : 0 ≤ S.evΦ x / S.evU x := div_nonneg (S.Φ_nonneg hx') h1.le
    have h3 : 0 ≤ S.psi d x := mul_nonneg (Real.rpow_nonneg h1.le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg h0 h3), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have h4 : S.evU x ^ r * W.g x ^ (-(d / 2 + (0 : ℕ) + r)) =
        S.evU x ^ (-(d / 2)) * (1 + S.evΦ x / S.evU x) ^ (-(d / 2 + r)) := by
      have h5 : W.g x = S.evU x * (1 + S.evΦ x / S.evU x) := by
        rw [S.eval_G]
        field_simp
      rw [h5, Real.mul_rpow h1.le (by linarith), ← mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add h1]
      norm_num
    rw [h4, mul_left_comm, WeightFamily.Split.psi]
    exact mul_le_mul_of_nonneg_left (hC _ h2) (Real.rpow_nonneg h1.le _)

end Family

/-! ### The value as an integral -/

/-- The first polynomial of the lines of a sector. It does not depend on `t`. -/
noncomputable def symU (P : Prob) (k : ℕ) (x : Fin (P.sec k).N → ℝ) : ℝ :=
  (loopBlock (((P.sec k).form P.L 0).Q (mellinZeroExtend (P.sec k).lines x))).det

/-- The exponent for the lines of a sector. -/
noncomputable def symE (P : Prob) (k : ℕ) (t : ℝ) (x : Fin (P.sec k).N → ℝ) : ℝ :=
  ∑ i, x i * ((P.sec k).form P.L t).m ((P.sec k).lines i) +
    P.sq t * schur (((P.sec k).form P.L 0).Q (mellinZeroExtend (P.sec k).lines x))

/-- The exponent grows with `t`. -/
theorem symE_eq (h : P.s₁ = 0) (t : ℝ) (x : Fin (P.sec k).N → ℝ) :
    symE P k t x = symE P k 0 x + t * ∑ i : Fin (P.sec k).N, x i * (((P.sec k).var i).b : ℝ) := by
  have h1 (t : ℝ) : ∑ i, x i * ((P.sec k).form P.L t).m ((P.sec k).lines i) =
      ∑ i : Fin (P.sec k).N, x i * (((P.sec k).var i).a : ℝ) +
        t * ∑ i : Fin (P.sec k).N, x i * (((P.sec k).var i).b : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x i * (((P.sec k).var i).a + ((P.sec k).var i).b * t : ℝ) = _
    ring
  have h2 : P.sq t = P.sq 0 := by simp [Prob.sq, h]
  rw [symE, symE, h1 t, h1 0, h2]
  ring

/-- **The integrand.** -/
noncomputable def schR (P : Prob) (k : ℕ) (n : Fin (P.sec k).N → ℤ) (d t : ℝ)
    (x : Fin (P.sec k).N → ℝ) : ℝ :=
  (∏ i, x i ^ (n i - 1)) * (symU P k x ^ (-(d / 2)) * Real.exp (-symE P k t x))

section Fams

variable {n : Fin (P.sec k).N → ℤ} {d t : ℝ}

theorem family_psi (A : ((P.sec k).form P.L t).Family (P.sec k).lines (P.sq t))
    {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) :
    0 < symU P k x ∧ A.S.psi d x = symU P k x ^ (-(d / 2)) * Real.exp (-symE P k t x) := by
  have h1 : symU P k x = A.S.evU x := A.evalU x hx
  have h2 : symU P k x * symE P k t x = A.S.evΦ x := A.evalΦ x hx
  have h3 := A.S.U_pos hx
  rw [← h1] at h3
  refine ⟨h3, ?_⟩
  rw [WeightFamily.Split.psi, ← h1, ← h2, mul_div_cancel_left₀ _ h3.ne']

theorem Prob.FamsOn.symU_pos (h : P.FamsOn k E U) {x : Fin (P.sec k).N → ℝ}
    (hx : x ∈ orth (Fin (P.sec k).N)) : 0 < symU P k x := by
  obtain ⟨-, F, a, b, -, A, -⟩ := h
  exact (family_psi (d := 4) (A 1 one_pos) hx).1

theorem Prob.FamsOn.integrable (h : P.FamsOn k E U) {r : ℕ}
    (hp : PosR (P.sec k).N P.L E U d r n 0) (ht : 0 < t) :
    IntegrableOn (schR P k n d t) (orth (Fin (P.sec k).N)) := by
  obtain ⟨-, F, a, b, ⟨h1, h2, -⟩, A, hA⟩ := h
  have h3 := integrable_psi (A t ht).S (E := E) (U := U) (d := d) (r := r) (n := n)
    (by rw [(hA t ht).1, h1]) (by rw [(hA t ht).1, h2]) (by rw [(A t ht).l_eq]; exact hp)
  refine h3.congr_fun (fun x hx => ?_) (measurableSet_posOrthant _)
  simp only [schR, (family_psi (d := d) (A t ht) hx).2]

/-- **The value of a convergent label** as an integral. -/
theorem Prob.FamsOn.value_eq (h : P.FamsOn k E U) (hκ : κ / 16 ^ 9 = k)
    (h1 : ∀ i < (P.sec k).N, 7 ≤ dgt κ i) (h2 : ∀ j < (P.sec k).M, dgt κ ((P.sec k).N + j) = 6)
    (hd : Irr d) (ht : 0 < t)
    (hi : IntegrableOn (schR P k (linePow (P.sec k).N κ) d t) (orth (Fin (P.sec k).N))) :
    P.value d t κ = (((∏ i, (Real.Gamma (linePow (P.sec k).N κ i))⁻¹) *
      ∫ x in orth (Fin (P.sec k).N), schR P k (linePow (P.sec k).N κ) d t x : ℝ) : ℂ) := by
  have hF := (h.fams.fine hd ht).2
  obtain ⟨-, F, a, b, -, A, -⟩ := h
  set n : Fin (P.sec k).N → ℤ := linePow (P.sec k).N κ with hn
  have hn1 (i : Fin (P.sec k).N) : 1 ≤ n i := by
    have := h1 i i.2
    simp only [hn, linePow]
    omega
  have hidx (i : Fin (P.sec k).N) :
      idx ((P.sec k).N + (P.sec k).M) κ ((P.sec k).lines i) = n i := rfl
  have hoff : ∀ b ∉ range (P.sec k).lines, idx ((P.sec k).N + (P.sec k).M) κ b = 0 := by
    intro j hj
    refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j hj
    · exact absurd ⟨i, rfl⟩ hi
    · have h11 := h2 i i.2
      change (dgt κ ((P.sec k).N + i) : ℤ) - 6 = 0
      rw [h11]
      rfl
  have h3 := hF.isVal (fun b hb => (hoff b hb).le) 0
    ⟨fun i => by simpa [hidx] using hn1 i, fun b hb => by simpa using hoff b hb⟩
  have h4 : IntegrableOn (fun x => (((∏ i, (Real.Gamma (n i))⁻¹) * schR P k n d t x : ℝ) : ℂ))
      (orth (Fin (P.sec k).N)) := (hi.const_mul _).ofReal
  have h5 := (HasVal.of_integrableOn h4).congr (g' := ((P.sec k).form P.L t).dens
    (P.sec k).lines d (P.sq t) (idx _ κ) 0) fun x hx => ?_
  · rw [P.value_eq hκ, Prob.val, h3.unique h5, integral_complex_ofReal, integral_const_mul]
  · have h6 := (A t ht).gauss_eq (d := d) hx
    have h7 : (A t ht).S.evU x ^ (-(d / 2)) * Real.exp (-((A t ht).S.evΦ x / (A t ht).S.evU x)) =
      (A t ht).S.psi d x := rfl
    rw [GaussForm.dens, F3cJet.insPow_zero, h6, h7, (family_psi (A t ht) hx).2, schR]
    simp only [hidx, Pi.zero_apply, Nat.cast_zero, add_zero, Finset.prod_mul_distrib]
    push_cast [← Complex.Gamma_ofReal]
    ring

end Fams

/-! ### Derivatives -/

/-- **The derivative of a label** in a sector in which only the constant of the variable `i` depends
on `t`, with the coefficient `1`. -/
theorem Prob.Fams.hasDerivAt_value (h : P.Fams k) {i : ℕ} (hκ : κ / 16 ^ 9 = k)
    (hc : (decide (P.s₁ = 0) && (decide ((P.sec k).M = 0) && (decide (i < (P.sec k).N) &&
      (decide ((P.sec k).N ≤ 9) && (decide (dgt κ i ≤ 14) && (List.range (P.sec k).N).all fun j =>
        decide (((P.sec k).var j).b = if j = i then 1 else 0)))))) = true)
    {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    HasDerivAt (fun t => P.value d t κ)
      (-(((dgt κ i : ℤ) - 6 : ℤ) * P.value d t (κ + 16 ^ i))) t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hs, hM, hi, hN, h14, hb⟩ := hc
  have hi' : i < (P.sec k).N + (P.sec k).M := by omega
  have h1 := h.hasDerivAt_val hs hd h0 ht (n := idx _ κ) fun b hb =>
    absurd (mem_range_lines.2 (by have := b.2; omega)) hb
  rw [Finset.sum_eq_single_of_mem (⟨i, hi'⟩ : Fin ((P.sec k).N + (P.sec k).M))
    (Finset.mem_univ _) fun b _ hbi => ?_] at h1
  · simp only [hb i hi, ite_true, Int.cast_one, one_mul] at h1
    rw [← idx_add h14 hi', ← P.value_eq ((sec_add h14 (by omega)).trans hκ)] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun s => P.value_eq hκ)
  · rw [hb b (by have := b.2; omega), ite_eq_right fun h => hbi (Fin.ext h)]
    simp

/-! ### Decay -/

/-- **A label that passes the check is tame.** -/
theorem Prob.FamsOn.tame (h : P.FamsOn k E U) {r : ℕ} (hc : decayOk P k E U r κ = true) :
    Tame fun d t => P.value d t κ := by
  simp only [decayOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, i₀, hi₀, h7⟩ := hc
  obtain ⟨δ', hδ', hN⟩ := Metric.eventually_nhds_iff.1 (posR_of_convR h4)
  set n := linePow (P.sec k).N κ with hn
  set δ := δ' / 2 with hδ
  have h0 : 0 < δ := half_pos hδ'
  have hi {d t : ℝ} (hd : |d - 4| ≤ δ) (ht : 0 < t) :
      IntegrableOn (schR P k n d t) (orth (Fin (P.sec k).N)) :=
    h.integrable (hN (by rw [Real.dist_eq]; exact hd.trans_lt (half_lt_self hδ'))) ht
  have hm {t : ℝ} (ht : 0 < t) := hi (d := 4 - δ) (by simp [abs_of_pos h0]) ht
  have hp {t : ℝ} (ht : 0 < t) := hi (d := 4 + δ) (by simp [abs_of_pos h0]) ht
  set c : ℝ := ∏ i, (Real.Gamma (n i))⁻¹ with hcdef
  have hc0 : 0 ≤ c := by
    refine Finset.prod_nonneg fun i _ => inv_nonneg.2 (Real.Gamma_pos_of_pos ?_).le
    have h8 := h2 i i.2
    have h9 : 0 < n i := by simp only [hn, linePow]; omega
    exact_mod_cast h9
  have hO := measurableSet_posOrthant (P.sec k).N
  have hq {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) :
      0 ≤ ∏ i, x i ^ (n i - 1) :=
    Finset.prod_nonneg fun i _ => zpow_nonneg (mem_orth.1 hx i).le _
  have hU {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) := h.symU_pos hx
  have hs {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) (d t : ℝ) :
      0 ≤ schR P k n d t x :=
    mul_nonneg (hq hx) (mul_nonneg (Real.rpow_nonneg (hU hx).le _) (Real.exp_pos _).le)
  have hb {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) :
      0 < ∑ i : Fin (P.sec k).N, x i * (((P.sec k).var i).b : ℝ) := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (mem_orth.1 hx j).le
      (by exact_mod_cast h6 j j.2)) ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, mul_pos (mem_orth.1 hx _) ?_⟩
    exact_mod_cast (zero_lt_one.trans_le h7)
  have ha {x : Fin (P.sec k).N → ℝ} (hx : x ∈ orth (Fin (P.sec k).N)) (d : ℝ) {t t' : ℝ}
      (ht : t ≤ t') : schR P k n d t' x ≤ schR P k n d t x := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.rpow_nonneg (hU hx).le _)) (hq hx)
    rw [symE_eq h5 t, symE_eq h5 t']
    linarith [mul_le_mul_of_nonneg_right ht (hb hx).le]
  have ht0 (d : ℝ) (hd : |d - 4| ≤ δ) : Tendsto (fun t => ∫ x in orth (Fin (P.sec k).N),
      schR P k n d t x) atTop (𝓝 0) := by
    rw [← integral_zero (Fin (P.sec k).N → ℝ) ℝ
      (μ := volume.restrict (orth (Fin (P.sec k).N)))]
    refine tendsto_integral_filter_of_dominated_convergence (schR P k n d 1) ?_ ?_
      (hi hd one_pos) ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (hi hd ht).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with t ht
      filter_upwards [ae_restrict_mem hO] with x hx
      rw [Real.norm_of_nonneg (hs hx d t)]
      exact ha hx d ht
    · filter_upwards [ae_restrict_mem hO] with x hx
      have h8 : Tendsto (fun t => -symE P k t x) atTop atBot := by
        refine tendsto_neg_atTop_atBot.comp (((tendsto_atTop_add_const_left _ (symE P k 0 x)
          (tendsto_id.atTop_mul_const (hb hx)))).congr fun t => (symE_eq h5 t x).symm)
      have h9 := ((Real.tendsto_exp_atBot.comp h8).const_mul
        (symU P k x ^ (-(d / 2)))).const_mul (∏ i, x i ^ (n i - 1))
      rw [mul_zero, mul_zero] at h9
      exact h9
  have hv {d t : ℝ} (hd : |d - 4| < δ) (hI : Irr d) (ht : 0 < t) :=
    h.value_eq h1 h2 h3 hI ht (hi hd.le ht)
  refine ⟨δ, fun t => c * ((∫ x in orth (Fin (P.sec k).N), schR P k n (4 - δ) t x) +
    ∫ x in orth (Fin (P.sec k).N), schR P k n (4 + δ) t x), fun d t => c *
    ∫ x in orth (Fin (P.sec k).N), schR P k n d t x, h0, fun d hd hI t ht => hv hd hI ht,
    fun d _ _ t _ => mul_nonneg hc0 (setIntegral_nonneg hO fun x hx => hs hx d t),
    fun d hd _ t t' ht htt => mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (hi hd.le (ht.trans_le htt)) (hi hd.le ht) hO fun x hx => ha hx d htt) hc0,
    fun d hd _ t ht => mul_le_mul_of_nonneg_left ?_ hc0, ?_⟩
  · rw [← integral_add (hm ht) (hp ht)]
    refine setIntegral_mono_on (hi hd.le ht) ((hm ht).add (hp ht)) hO fun x hx => ?_
    simp only [schR, ← mul_add, ← add_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (hq hx)
    rw [add_comm]
    obtain ⟨h8, h9⟩ := abs_lt.1 hd
    exact WeightFamily.Params.rpow_le_add (hU hx) (by linarith) (by linarith)
  · have h8 := ((ht0 (4 - δ) (by simp [abs_of_pos h0])).add
      (ht0 (4 + δ) (by simp [abs_of_pos h0]))).const_mul c
    rwa [add_zero, mul_zero] at h8

end QED.DimReg.GaussCert
end
