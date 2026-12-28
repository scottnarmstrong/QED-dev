/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ExtraRows
public import QED.FourLoop.LoopB.NumberJoin
public import QED.FourLoop.LoopB.PackedForms
public import QED.FourLoop.Passage.RowLeg
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic

/-!
# Relations between functions from their decay or from one point

A linear form `f` in the functions, with polynomials in `x` as coefficients, can satisfy an equation
of its own, `(P / D * f)' = 0` with two polynomials `P` and `D`; for example `P = (x - a) ^ k` for
`f' = -k / (x - a) * f`. Then `P / D * f` is constant for large `x`. If the functions decay so fast
that it tends to zero, then `f = 0` for large `x`, and hence for all `x > 0`, because the limits of
the functions at `d = 4` are analytic there. No point has to be left out in the result. One value
at a single point `x₀ > 0` can take the place of the decay.

* `gapForm`: the form `P * D * f' + (P' * D - P * D') * f` in the functions and their derivatives;
* `decayTest`: the test of the degrees against the exponents of the decay;
* `Form.Vanishes.of_decay`: **the relation `f = 0` at `d = 4`** from the equation `gapForm = 0`
  outside a finite set, and the decay of the functions;
* `Form.Vanishes.of_point`: the same from the value of the form at one point;
* `Form.Vanishes.of_point_slope`: the same at a simple zero of `D`, from the derivative;
* `Form.Vanishes.everywhere`: a form that vanishes outside a finite set vanishes for all `x > 0`.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set Asymptotics
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.SetThree.Num (toFour toFour_dims irr_of_dims Small)
open QED.FourLoop.LoopB.Families (slopeSide seedsOk hasDerivAt_sideVal limit_conv convLab
  convLab_spec)
open QED.FourLoop.LoopB.NumberB (one sideVal_one)

variable {K : ℕ} {bad : Finset ℝ}

/-- **The equation of a form** `f` of the first `K` functions: `P * D * f' + (P' * D - P * D') * f`,
where the derivative of the function `j` has the column `K + j`. -/
def gapForm (K : ℕ) (P D : List ℤ) (f : Form) : Form :=
  f.flatMap fun q => [(K + q.1, mulL (mulL P D) q.2),
    (q.1, addL (mulL (addL (mulL (Leg.derL P) D) (scaleL (-1) (mulL P (Leg.derL D)))) q.2)
      (mulL (mulL P D) (Leg.derL q.2)))]

/-- **The test of the degrees.** The function `j` has the decay `x ^ (-p / q)` with
`(p, q) = dec j`, and for each term `c` of the form the degree of `P * c` is smaller than the degree
of `D` plus `p / q`. The leading coefficient of `D` is not zero, and `P` is not zero. -/
def decayTest (K : ℕ) (dec : ℕ → ℕ × ℕ) (P D : List ℤ) (f : Form) : Bool :=
  P.any (fun c => !decide (c = 0)) && !decide (D.getD (D.length - 1) 0 = 0) &&
    f.all fun q => Nat.blt q.1 K && Nat.blt 0 (dec q.1).2 &&
      Nat.blt ((dec q.1).2 * (P.length - 1 + (q.2.length - 1)))
        ((dec q.1).2 * (D.length - 1) + (dec q.1).1)

section Growth

theorem coeff_listPoly (l : List ℤ) : ∀ k : ℕ, (listPoly l).coeff k = (l.getD k 0 : ℝ) := by
  induction l with
  | nil => simp [listPoly]
  | cons c l ih =>
    intro k
    cases k with
    | zero => simp [listPoly]
    | succ k =>
      rw [listPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

theorem natDegree_listPoly (l : List ℤ) : (listPoly l).natDegree ≤ l.length - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_listPoly, List.getD_eq_default _ _ (by omega), Int.cast_zero]

/-- A polynomial that is not zero has no zeros for large `x`. -/
theorem evp_ne_atTop {l : List ℤ} {k : ℕ} (h : l.getD k 0 ≠ 0) : ∀ᶠ x in atTop, evp l x ≠ 0 := by
  have h1 : listPoly l ≠ 0 := fun h0 => h (by
    have h2 := coeff_listPoly l k
    rw [h0, Polynomial.coeff_zero] at h2
    exact_mod_cast h2.symm)
  obtain ⟨B, hB⟩ := ((listPoly l).roots.toFinset.finite_toSet).bddAbove
  filter_upwards [eventually_gt_atTop B] with x hx h0
  refine hx.not_ge (hB ?_)
  simpa [h1, eval_listPoly] using h0

/-- **A term of the form tends to zero.** -/
theorem tendsto_term {P D c : List ℤ} {p q : ℕ} {g : ℝ → ℝ} {C : ℝ} (hq : 0 < q)
    (hD : D.getD (D.length - 1) 0 ≠ 0)
    (h : q * (P.length - 1 + (c.length - 1)) < q * (D.length - 1) + p)
    (hg : ∀ x : ℝ, 1 ≤ x → |g x| ≤ C * x ^ (-((p : ℝ) / q))) :
    Tendsto (fun x => evp P x / evp D x * (evp c x * g x)) atTop (𝓝 0) := by
  set a := P.length - 1 + (c.length - 1)
  set b := D.length - 1
  have hb : (listPoly D).coeff b ≠ 0 := by
    rw [coeff_listPoly]
    exact_mod_cast hD
  have h1 : (fun x => (listPoly P * listPoly c * Polynomial.X ^ b).eval x) =O[atTop]
      fun x => (listPoly D * Polynomial.X ^ a).eval x := by
    refine Polynomial.isBigO_atTop_of_degree_le _ _ ?_
    have h2 : listPoly D ≠ 0 := fun h0 => hb (by rw [h0, Polynomial.coeff_zero])
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero h2 (pow_ne_zero _ Polynomial.X_ne_zero)),
      Polynomial.natDegree_mul_X_pow _ h2]
    refine Polynomial.degree_le_of_natDegree_le ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    have h3 := Polynomial.natDegree_mul_le (p := listPoly P) (q := listPoly c)
    have h4 := natDegree_listPoly P
    have h5 := natDegree_listPoly c
    have h6 := Polynomial.le_natDegree_of_ne_zero hb
    omega
  have h2 : g =O[atTop] fun x : ℝ => x ^ (-((p : ℝ) / q)) := by
    refine .of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)]
    exact hg x hx
  have h3 : (fun x => evp P x / evp D x * (evp c x * g x)) =O[atTop]
      fun x : ℝ => x ^ (-((b : ℝ) + p / q - a)) := by
    refine ((h1.mul h2).mul (isBigO_refl (fun x => (evp D x)⁻¹ * (x ^ b)⁻¹) atTop)).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_listPoly]
      have := (pow_pos hx b).ne'
      field_simp
    · filter_upwards [eventually_gt_atTop 0, evp_ne_atTop hD] with x hx h0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eval_listPoly]
      rw [show -((b : ℝ) + p / q - a) = a + -((p : ℝ) / q) + -(b : ℝ) by ring,
        Real.rpow_add hx, Real.rpow_add hx, Real.rpow_neg hx.le (b : ℝ), Real.rpow_natCast,
        Real.rpow_natCast]
      field_simp
  refine h3.trans_tendsto (tendsto_rpow_neg_atTop ?_)
  have h4 : (0 : ℝ) < q := by exact_mod_cast hq
  have h5 : (q : ℝ) * a < q * b + p := by exact_mod_cast h
  have h6 : (a : ℝ) < b + p / q := by
    rw [← mul_lt_mul_iff_right₀ h4, mul_add, mul_div_cancel₀ _ h4.ne']
    exact h5
  linarith

end Growth

/-- The limit of a function at `d = 4` and of its derivative. -/
theorem exists_limit_label {κ : ℕ} (conv : convLab κ = true) (seed : seedsOk (one κ) = true) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Ioi 0) ∧ ∀ x₀ : ℝ, 0 < x₀ →
      Tendsto (fun p : ℝ × ℝ => (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4) (one κ)).re)
        (toFour ×ˢ 𝓝 x₀) (𝓝 (g x₀)) ∧
      Tendsto (fun p : ℝ × ℝ => (sideVal (lab p.1 p.2) p.2 ((p.1 : ℂ) - 4)
        (slopeSide (one κ))).re) (toFour ×ˢ 𝓝 x₀) (𝓝 (deriv g x₀)) := by
  obtain ⟨h1, h2⟩ := convLab_spec conv
  obtain ⟨G, hG, hlim⟩ := limit_conv (l := toFour) h1 h2 nhdsWithin_le_nhds
    (toFour_dims.mono fun d hd => irr_of_dims hd)
  refine ⟨fun x => (G x).re, fun x hx =>
    (Complex.reCLM.analyticAt _).comp (hG x hx), fun x₀ h0 => ⟨?_, ?_⟩⟩
  · simp only [sideVal_one]
    exact (Complex.continuous_re.tendsto _).comp (hlim x₀ h0).1
  · have h3 : deriv (fun x => (G x).re) x₀ = (deriv G x₀).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀
        (hG x₀ h0).differentiableAt.hasDerivAt).deriv
    rw [h3]
    refine ((Complex.continuous_re.tendsto _).comp (hlim x₀ h0).2).congr' ?_
    filter_upwards [toFour_dims.prod_mk (lt_mem_nhds h0)] with p hp
    have h4 := hasDerivAt_sideVal (irr_of_dims hp.1) (zero_lt_four.trans hp.1.1) hp.2
      ((p.1 : ℂ) - 4) seed
    simp only [sideVal_one] at h4
    exact congrArg Complex.re h4.deriv

theorem hasDerivAt_formSum {g : ℕ → ℝ → ℝ} {f : Form} {x : ℝ}
    (hg : ∀ q ∈ f, HasDerivAt (g q.1) (deriv (g q.1) x) x) :
    HasDerivAt (fun x => f.sum (fun l => evp l x) fun j => g j x)
      (f.map fun q => evp (Leg.derL q.2) x * g q.1 x + evp q.2 x * deriv (g q.1) x).sum x := by
  induction f with
  | nil => simpa [Form.sum] using hasDerivAt_const x (0 : ℝ)
  | cons q f ih =>
    have h := ((Leg.hasDerivAt_evp q.2 x).mul (hg q List.mem_cons_self)).add
      (ih fun r hr => hg r (List.mem_cons_of_mem _ hr))
    exact h

theorem analyticOnNhd_evp (l : List ℤ) (S : Set ℝ) : AnalyticOnNhd ℝ (evp l) S := by
  intro x _
  have h : evp l = fun x => ∑ k ∈ Finset.range l.length, (l.getD k 0 : ℝ) * x ^ k :=
    funext (Leg.evp_eq l)
  rw [h]
  fun_prop

theorem analyticOnNhd_formSum {g : ℕ → ℝ → ℝ} {S : Set ℝ} {f : Form}
    (hg : ∀ q ∈ f, AnalyticOnNhd ℝ (g q.1) S) :
    AnalyticOnNhd ℝ (fun x => f.sum (fun l => evp l x) fun j => g j x) S := by
  induction f with
  | nil => exact fun x _ => by simpa [Form.sum] using analyticAt_const
  | cons q f ih =>
    intro x hx
    have h1 := analyticOnNhd_evp q.2 S x hx
    have h := (h1.mul (hg q List.mem_cons_self x hx)).add
      (ih (fun r hr => hg r (List.mem_cons_of_mem _ hr)) x hx)
    exact h

/-- The value of the equation of a form. -/
theorem gapForm_sum (P D : List ℤ) (V : ℕ → ℝ) (x : ℝ) : ∀ f : Form,
    (gapForm K P D f).sum (fun l => evp l x) V = evp P x * evp D x *
      (f.map fun q => evp (Leg.derL q.2) x * V q.1 + evp q.2 x * V (K + q.1)).sum +
        (evp (Leg.derL P) x * evp D x - evp P x * evp (Leg.derL D) x) *
          f.sum (fun l => evp l x) V
  | [] => by simp [gapForm, Form.sum]
  | q :: f => by
    have h := gapForm_sum P D V x f
    simp only [gapForm, Form.sum, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evp_mulL, evp_addL,
      evp_scaleL] at h ⊢
    rw [h]
    push_cast
    ring

/-- A sum over a form has the limit of its terms. -/
theorem tendsto_formSum {V : ℝ → ℝ → ℕ → ℝ} {W : ℕ → ℝ} {x₀ : ℝ} : ∀ {f : Form},
    (∀ q ∈ f, Tendsto (fun p : ℝ × ℝ => V p.1 p.2 q.1) (toFour ×ˢ 𝓝 x₀) (𝓝 (W q.1))) →
      Tendsto (fun p : ℝ × ℝ => f.sum (fun l => evp l p.2) (V p.1 p.2)) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (f.sum (fun l => evp l x₀) W))
  | [], _ => by simp [Form.sum]
  | q :: f, h => by
    have h1 := (((continuous_evp q.2).tendsto x₀).comp (tendsto_snd (f := toFour))).mul
      (h q List.mem_cons_self)
    have h2 := tendsto_formSum fun r hr => h r (List.mem_cons_of_mem _ hr)
    simpa only [Form.sum, List.map_cons, List.sum_cons, Function.comp_apply] using h1.add h2

/-- The value at `x` of a form in functions of `x`. -/
def formVal (f : Form) (g : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := f.sum (fun l => evp l x) fun j => g j x

/-- The derivative of a form of the first `K` functions. -/
def slopeForm (K : ℕ) (f : Form) : Form :=
  f.flatMap fun q => [(K + q.1, q.2), (q.1, Leg.derL q.2)]

theorem slopeForm_sum (V : ℕ → ℝ) (x : ℝ) : ∀ f : Form,
    (slopeForm K f).sum (fun l => evp l x) V =
      (f.map fun q => evp (Leg.derL q.2) x * V q.1 + evp q.2 x * V (K + q.1)).sum
  | [] => by simp [slopeForm, Form.sum]
  | q :: f => by
    have h := slopeForm_sum V x f
    simp only [slopeForm, Form.sum, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
    rw [h]
    ring

/-- **The solution of the equation of a form.** The limits `g` of the functions are analytic, and
`P * f = c * D` for a constant `c` and every `x > 0`. -/
theorem exists_const_of_gap {label : Fin K → ℕ} {P D : List ℤ} {f : Form} {k : ℕ}
    (h : (gapForm K P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (hf : ∀ q ∈ f, q.1 < K) (hD : D.getD k 0 ≠ 0) (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true) :
    ∃ g : ℕ → ℝ → ℝ, (∀ q ∈ f, AnalyticOnNhd ℝ (g q.1) (Ioi 0)) ∧
      (∀ x₀ : ℝ, 0 < x₀ → ∀ q ∈ f,
        Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 q.1)
          (toFour ×ˢ 𝓝 x₀) (𝓝 (g q.1 x₀)) ∧
        Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 (K + q.1))
          (toFour ×ˢ 𝓝 x₀) (𝓝 (deriv (g q.1) x₀))) ∧
      ∃ c : ℝ, ∀ x : ℝ, 0 < x → evp P x * formVal f g x = c * evp D x := by
  classical
  choose G hG hlim using fun j => exists_limit_label (conv j) (seeds j)
  set g : ℕ → ℝ → ℝ := fun n => if h : n < K then G ⟨n, h⟩ else 0 with hg
  have g_eq {n : ℕ} (h : n < K) : g n = G ⟨n, h⟩ := dite_eq_left h
  have lt {q : ℕ × List ℤ} (hq : q ∈ f) : q.1 < K := hf q hq
  have hga {q : ℕ × List ℤ} (hq : q ∈ f) : AnalyticOnNhd ℝ (g q.1) (Ioi 0) :=
    g_eq (lt hq) ▸ hG _
  -- the limits of the columns
  have col {x₀ : ℝ} (h0 : 0 < x₀) {q : ℕ × List ℤ} (hq : q ∈ f) :
      Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 q.1)
        (toFour ×ˢ 𝓝 x₀) (𝓝 (g q.1 x₀)) := by
    rw [g_eq (lt hq)]
    refine (hlim ⟨q.1, lt hq⟩ x₀ h0).1.congr fun p => ?_
    rw [extVal_fun (fun j => one (label j)) p.1 p.2 ⟨q.1, lt hq⟩]
    simp [fam]
  have slope {x₀ : ℝ} (h0 : 0 < x₀) {q : ℕ × List ℤ} (hq : q ∈ f) :
      Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 (K + q.1))
        (toFour ×ˢ 𝓝 x₀) (𝓝 (deriv (g q.1) x₀)) := by
    rw [g_eq (lt hq)]
    refine (hlim ⟨q.1, lt hq⟩ x₀ h0).2.congr fun p => ?_
    exact (extVal_slope (fun j => one (label j)) le_rfl p.1 p.2 ⟨q.1, lt hq⟩).symm
  set F : ℝ → ℝ := formVal f g with hF
  set F' : ℝ → ℝ := fun x =>
    (f.map fun q => evp (Leg.derL q.2) x * g q.1 x + evp q.2 x * deriv (g q.1) x).sum with hF'
  have dF {x : ℝ} (hx : 0 < x) : HasDerivAt F (F' x) x :=
    hasDerivAt_formSum fun q hq => (hga hq x hx).differentiableAt.hasDerivAt
  -- the equation at `d = 4`
  have eqn {x : ℝ} (hx : 0 < x) (hb : x ∉ bad) : evp P x * evp D x * F' x +
      (evp (Leg.derL P) x * evp D x - evp P x * evp (Leg.derL D) x) * F x = 0 := by
    have h1 := h x hx hb
    set W : ℕ → ℝ := fun n => if n < K then g n x else deriv (g (n - K)) x with hW
    have h2 := tendsto_formSum (V := extVal (fun j => one (label j)) K) (W := W) (x₀ := x)
      (f := gapForm K P D f) (by
        intro r hr
        obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
        rw [List.mem_pair] at hr
        obtain rfl | rfl := hr
        · have h3 : W (K + q.1) = deriv (g q.1) x := by simp [hW]
          exact h3 ▸ slope hx (q := q) hq
        · have h3 : W q.1 = g q.1 x := ite_eq_left (lt hq)
          exact h3 ▸ col hx (q := q) hq)
    have h3 := tendsto_nhds_unique h2 h1
    rw [gapForm_sum] at h3
    rw [← h3]
    have h4 : F x = f.sum (fun l => evp l x) W :=
      congrArg List.sum (List.map_congr_left fun q hq => by simp [hW, lt hq])
    have h5 : F' x =
        (f.map fun q => evp (Leg.derL q.2) x * W q.1 + evp q.2 x * W (K + q.1)).sum :=
      congrArg List.sum (List.map_congr_left fun q hq => by simp [hW, lt hq])
    rw [h4, h5]
  -- `P / D * f` is constant for large `x`
  obtain ⟨B, hB⟩ := bad.finite_toSet.bddAbove
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, M ≤ x → 1 ≤ x ∧ x ∉ bad ∧ evp D x ≠ 0 := by
    refine eventually_atTop.1 ?_
    filter_upwards [eventually_ge_atTop 1, evp_ne_atTop hD,
      eventually_gt_atTop B] with x h1 h2 h4
    exact ⟨h1, fun h5 => h4.not_ge (hB h5), h2⟩
  set H : ℝ → ℝ := fun x => evp P x / evp D x * F x with hH
  have dH {x : ℝ} (hx : M ≤ x) : HasDerivAt H 0 x := by
    obtain ⟨h1, h2, h3⟩ := hM x hx
    have h0 := zero_lt_one.trans_le h1
    refine (((Leg.hasDerivAt_evp P x).div (Leg.hasDerivAt_evp D x) h3).mul (dF h0)).congr_deriv ?_
    have h4 := eqn h0 h2
    simp only [Pi.div_apply]
    field_simp
    linear_combination h4
  have hc {x : ℝ} (hx : M ≤ x) : H x = H M :=
    constant_of_has_deriv_right_zero (fun y hy => (dH hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (dH hy.1).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  -- both sides are analytic
  have hFa : AnalyticOnNhd ℝ F (Ioi 0) := analyticOnNhd_formSum fun q hq => hga hq
  refine ⟨g, fun q hq => hga hq, fun x₀ h0 q hq => ⟨col h0 hq, slope h0 hq⟩, H M, fun x hx => ?_⟩
  have h1 : EqOn (fun x => evp P x * F x) (fun x => H M * evp D x) (Ioi 0) := by
    refine ((analyticOnNhd_evp P _).mul hFa).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul (analyticOnNhd_evp D _)) isPreconnected_Ioi
      (z₀ := M + 1) (by have := (hM M le_rfl).1; simp only [mem_Ioi]; linarith) ?_
    filter_upwards [lt_mem_nhds (lt_add_one M)] with x hx
    have h2 := (hM x hx.le).2.2
    rw [← hc hx.le]
    simp only [hH]
    field_simp
  exact h1 hx

/-- If the constant is zero, the form tends to zero at every `x > 0`. -/
theorem Form.Vanishes.of_const {V : ℝ → ℝ → ℕ → ℝ} {P : List ℤ} {f : Form} {g : ℕ → ℝ → ℝ} {k : ℕ}
    (hP : P.getD k 0 ≠ 0) (hg : ∀ q ∈ f, AnalyticOnNhd ℝ (g q.1) (Ioi 0))
    (hlim : ∀ x₀ : ℝ, 0 < x₀ → ∀ q ∈ f,
      Tendsto (fun p : ℝ × ℝ => V p.1 p.2 q.1) (toFour ×ˢ 𝓝 x₀) (𝓝 (g q.1 x₀)))
    (h : ∀ x : ℝ, 0 < x → evp P x * formVal f g x = 0) : f.Vanishes ∅ V := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((evp_ne_atTop hP).and (eventually_gt_atTop 0))
  have h1 : EqOn (formVal f g) 0 (Ioi 0) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (analyticOnNhd_formSum hg) isPreconnected_Ioi (z₀ := M + 1)
      ((hM M le_rfl).2.trans (lt_add_one M)) ?_
    filter_upwards [lt_mem_nhds (lt_add_one M)] with x hx
    exact (mul_eq_zero.1 (h x (hM x hx.le).2)).resolve_left (hM x hx.le).1
  intro x₀ h0 _
  have h2 := tendsto_formSum (V := V) (W := fun j => g j x₀) (f := f) fun q hq => hlim x₀ h0 q hq
  rwa [show f.sum (fun l => evp l x₀) (fun j => g j x₀) = 0 from h1 h0] at h2

/-- **A relation from the decay of the functions.** The form `f` satisfies the equation `gapForm` at
`d = 4` outside the finite set `bad`, and the test compares the degrees with the decay of the
functions. Then `f` tends to zero for `d → 4` at every `x > 0`. -/
theorem Form.Vanishes.of_decay {label : Fin K → ℕ} {dec : ℕ → ℕ × ℕ} {P D : List ℤ} {f : Form}
    (h : (gapForm K P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (test : decayTest K dec P D f = true) (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true)
    (decay : ∀ j : Fin K, (∃ q ∈ f, q.1 = j) → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour,
      |(lab d x (label j)).re| ≤ C * x ^ (-(((dec j).1 : ℝ) / (dec j).2))) :
    f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  simp only [decayTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at test
  obtain ⟨⟨⟨a, ha, ha0⟩, hD⟩, hf⟩ := test
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
  have hP : P.getD k 0 ≠ 0 := by rwa [List.getD_eq_getElem _ _ hk]
  obtain ⟨g, hg, hlim, c, hc⟩ := exists_const_of_gap h
    (fun q hq => Nat.le_of_ble_eq_true (hf q hq).1.1) hD conv seeds
  have hdec {q : ℕ × List ℤ} (hq : q ∈ f) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |g q.1 x| ≤ C * x ^ (-(((dec q.1).1 : ℝ) / (dec q.1).2)) := by
    have hK : q.1 < K := Nat.le_of_ble_eq_true (hf q hq).1.1
    obtain ⟨C, hC⟩ := decay ⟨q.1, hK⟩ ⟨q, hq, rfl⟩
    refine ⟨C, fun x hx => ?_⟩
    have h1 := (((hlim x (zero_lt_one.trans_le hx) q hq).1).comp (tendsto_single (y := x))).abs
    refine le_of_tendsto h1 ?_
    filter_upwards [hC x hx] with d hd
    have h2 : extVal (fun j => one (label j)) K d x q.1 = (lab d x (label ⟨q.1, hK⟩)).re := by
      rw [extVal_fun (fun j => one (label j)) d x ⟨q.1, hK⟩]
      simp [fam, sideVal_one]
    simpa only [Function.comp_apply, h2] using hd
  have hlim0 : Tendsto (fun x => evp P x / evp D x * formVal f g x) atTop (𝓝 0) := by
    have h1 : ∀ l : Form, (∀ q ∈ l, q ∈ f) → Tendsto (fun x => evp P x / evp D x *
        l.sum (fun l => evp l x) fun j => g j x) atTop (𝓝 0) := by
      intro l
      induction l with
      | nil => exact fun _ => by simp [Form.sum]
      | cons q l ih =>
        intro hl
        have hq := hl q List.mem_cons_self
        obtain ⟨C, hC⟩ := hdec hq
        obtain ⟨⟨-, h2⟩, h3⟩ := hf q hq
        have h4 := (tendsto_term (Nat.le_of_ble_eq_true h2) hD (Nat.le_of_ble_eq_true h3) hC).add
          (ih fun r hr => hl r (List.mem_cons_of_mem _ hr))
        rw [add_zero] at h4
        refine h4.congr fun x => ?_
        simp only [Form.sum, List.map_cons, List.sum_cons]
        ring
    exact h1 f fun _ => id
  have hc0 : c = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim0
    filter_upwards [evp_ne_atTop hD, eventually_gt_atTop 0] with x h1 h2
    rw [div_mul_eq_mul_div, hc x h2, mul_div_cancel_right₀ _ h1]
  exact .of_const hP hg (fun x₀ h0 q hq => (hlim x₀ h0 q hq).1) fun x hx => by
    rw [hc x hx, hc0, zero_mul]

/-- The polynomials `P` and `D` are not zero, and the form has only the first `K` functions. -/
def pointTest (K : ℕ) (P D : List ℤ) (f : Form) : Bool :=
  P.any (fun c => !decide (c = 0)) && D.any (fun c => !decide (c = 0)) &&
    f.all fun q => Nat.blt q.1 K

theorem pointTest_spec {P D : List ℤ} {f : Form} (h : pointTest K P D f = true) :
    (∃ k, P.getD k 0 ≠ 0) ∧ (∃ k, D.getD k 0 ≠ 0) ∧ ∀ q ∈ f, q.1 < K := by
  have key {l : List ℤ} (h : l.any (fun c => !decide (c = 0)) = true) : ∃ k, l.getD k 0 ≠ 0 := by
    obtain ⟨a, ha, h1⟩ := List.any_eq_true.1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    exact ⟨k, by
      rw [List.getD_eq_getElem _ _ hk]
      simpa using h1⟩
  simp only [pointTest, Bool.and_eq_true] at h
  exact ⟨key h.1.1, key h.1.2, fun q hq => Nat.le_of_ble_eq_true (List.all_eq_true.1 h.2 q hq)⟩

/-- **A relation from its value at one point** `x₀ > 0` where `D` is not zero. The form satisfies
`gapForm` at `d = 4` outside the finite set `bad`; the point may be in `bad`. -/
theorem Form.Vanishes.of_point {label : Fin K → ℕ} {P D : List ℤ} {f : Form}
    (h : (gapForm K P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (test : pointTest K P D f = true) (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true) {x₀ : ℝ} (h0 : 0 < x₀) (hD : evp D x₀ ≠ 0)
    (hx : Tendsto (fun d => f.sum (fun l => evp l x₀) (extVal (fun j => one (label j)) K d x₀))
      toFour (𝓝 0)) : f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨⟨_, hP⟩, ⟨_, hD1⟩, hf⟩ := pointTest_spec test
  obtain ⟨g, hg, hlim, c, hc⟩ := exists_const_of_gap h hf hD1 conv seeds
  have h1 := (tendsto_formSum (V := extVal (fun j => one (label j)) K) (W := fun j => g j x₀)
    (f := f) fun q hq => (hlim x₀ h0 q hq).1).comp (tendsto_single (y := x₀))
  have h2 : formVal f g x₀ = 0 := tendsto_nhds_unique h1 hx
  have h3 := hc x₀ h0
  rw [h2, mul_zero, eq_comm, mul_eq_zero, or_iff_left hD] at h3
  exact .of_const hP hg (fun x₀ h0 q hq => (hlim x₀ h0 q hq).1) fun x hx => by
    rw [hc x hx, h3, zero_mul]

/-- **A relation from its derivative at one point** `x₀ > 0`, a simple zero of `D` where `P` is not
zero. A multiple `μ` of the form itself can be added to the derivative. -/
theorem Form.Vanishes.of_point_slope {label : Fin K → ℕ} {P D : List ℤ} {f : Form}
    (h : (gapForm K P D f).Vanishes bad (extVal (fun j => one (label j)) K))
    (test : pointTest K P D f = true) (conv : ∀ j, convLab (label j) = true)
    (seeds : ∀ j, seedsOk (one (label j)) = true) {x₀ : ℝ} (h0 : 0 < x₀) (hP0 : evp P x₀ ≠ 0)
    (hD0 : evp D x₀ = 0) (hD' : evp (Leg.derL D) x₀ ≠ 0) (μ : ℝ)
    (hx : Tendsto (fun d =>
      (slopeForm K f).sum (fun l => evp l x₀) (extVal (fun j => one (label j)) K d x₀) +
        μ * f.sum (fun l => evp l x₀) (extVal (fun j => one (label j)) K d x₀)) toFour (𝓝 0)) :
    f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  obtain ⟨⟨_, hP⟩, ⟨_, hD1⟩, hf⟩ := pointTest_spec test
  obtain ⟨g, hg, hlim, c, hc⟩ := exists_const_of_gap h hf hD1 conv seeds
  have h1 := (tendsto_formSum (V := extVal (fun j => one (label j)) K) (W := fun j => g j x₀)
    (f := f) fun q hq => (hlim x₀ h0 q hq).1).comp (tendsto_single (y := x₀))
  have h2 : formVal f g x₀ = 0 := by
    have h3 := hc x₀ h0
    rw [hD0, mul_zero, mul_eq_zero] at h3
    exact h3.resolve_left hP0
  set F' : ℝ := (f.map fun q =>
    evp (Leg.derL q.2) x₀ * g q.1 x₀ + evp q.2 x₀ * deriv (g q.1) x₀).sum with hF'
  -- the derivative of the form at the point
  set W : ℕ → ℝ := fun n => if n < K then g n x₀ else deriv (g (n - K)) x₀ with hW
  have h3 : F' = 0 := by
    have h4 := (tendsto_formSum (V := extVal (fun j => one (label j)) K) (W := W) (x₀ := x₀)
      (f := slopeForm K f) (by
        intro r hr
        obtain ⟨q, hq, hr⟩ := List.mem_flatMap.1 hr
        rw [List.mem_pair] at hr
        obtain rfl | rfl := hr
        · have h5 : W (K + q.1) = deriv (g q.1) x₀ := by simp [hW]
          exact h5 ▸ (hlim x₀ h0 q hq).2
        · have h5 : W q.1 = g q.1 x₀ := ite_eq_left (hf q hq)
          exact h5 ▸ (hlim x₀ h0 q hq).1)).comp (tendsto_single (y := x₀))
    have h5 := tendsto_nhds_unique (h4.add (h1.const_mul μ)) hx
    rw [show f.sum (fun l => evp l x₀) (fun j => g j x₀) = 0 from h2, mul_zero, add_zero,
      slopeForm_sum] at h5
    rw [← h5]
    exact congrArg List.sum (List.map_congr_left fun q hq => by simp [hW, hf q hq])
  have h4 : HasDerivAt (fun x => evp P x * formVal f g x) (evp P x₀ * F') x₀ := by
    refine ((Leg.hasDerivAt_evp P x₀).mul (hasDerivAt_formSum (f := f) fun q hq =>
      (hg q hq x₀ h0).differentiableAt.hasDerivAt)).congr_deriv ?_
    rw [show f.sum (fun l => evp l x₀) (fun j => g j x₀) = 0 from h2, mul_zero, zero_add]
  have h5 : HasDerivAt (fun x => evp P x * formVal f g x) (c * evp (Leg.derL D) x₀) x₀ :=
    ((Leg.hasDerivAt_evp D x₀).const_mul c).congr_of_eventuallyEq
      ((lt_mem_nhds h0).mono fun x hx => hc x hx)
  have h6 := h4.unique h5
  rw [h3, mul_zero, eq_comm, mul_eq_zero, or_iff_left hD'] at h6
  exact .of_const hP hg (fun x₀ h0 q hq => (hlim x₀ h0 q hq).1) fun x hx => by
    rw [hc x hx, h6, zero_mul]

/-- **No point has to be left out.** A form in the functions and their derivatives that tends to
zero at `d = 4` outside a finite set tends to zero at every `x > 0`, because the limits are
continuous. -/
theorem Form.Vanishes.everywhere {label : Fin K → ℕ} {f : Form}
    (h : f.Vanishes bad (extVal (fun j => one (label j)) K)) (hf : ∀ q ∈ f, q.1 < K + K)
    (conv : ∀ j, convLab (label j) = true) (seeds : ∀ j, seedsOk (one (label j)) = true) :
    f.Vanishes ∅ (extVal (fun j => one (label j)) K) := by
  classical
  choose G hG hlim using fun j => exists_limit_label (conv j) (seeds j)
  set W : ℕ → ℝ → ℝ := fun n =>
    if h : n < K then G ⟨n, h⟩ else if h : n - K < K then deriv (G ⟨n - K, h⟩) else 0 with hW
  have hWa (q) (hq : q ∈ f) : AnalyticOnNhd ℝ (W q.1) (Ioi 0) := by
    by_cases h1 : q.1 < K
    · simpa only [hW, h1, dite_true] using hG ⟨q.1, h1⟩
    · have h2 : q.1 - K < K := by have := hf q hq; omega
      simpa only [hW, h1, h2, dite_true, dite_false] using (hG ⟨q.1 - K, h2⟩).deriv
  have hWl (x₀ : ℝ) (h0 : 0 < x₀) (q) (hq : q ∈ f) :
      Tendsto (fun p : ℝ × ℝ => extVal (fun j => one (label j)) K p.1 p.2 q.1)
        (toFour ×ˢ 𝓝 x₀) (𝓝 (W q.1 x₀)) := by
    by_cases h1 : q.1 < K
    · have h3 := (hlim ⟨q.1, h1⟩ x₀ h0).1
      simp only [hW, h1, dite_true]
      refine h3.congr fun p => ?_
      rw [extVal_fun (fun j => one (label j)) p.1 p.2 ⟨q.1, h1⟩]
      simp [fam]
    · have h2 : q.1 - K < K := by have := hf q hq; omega
      have h3 := (hlim ⟨q.1 - K, h2⟩ x₀ h0).2
      have h4 : K + (q.1 - K) = q.1 := by omega
      simp only [hW, h1, h2, dite_true, dite_false]
      refine h3.congr fun p => ?_
      have h5 := extVal_slope (N := K) (fun j => one (label j)) le_rfl p.1 p.2 ⟨q.1 - K, h2⟩
      simp only [h4] at h5
      exact h5.symm
  have h1 (x : ℝ) (hx : 0 < x) (hb : x ∉ bad) : formVal f W x = 0 :=
    tendsto_nhds_unique ((tendsto_formSum (V := extVal (fun j => one (label j)) K)
      (W := fun j => W j x) (f := f) (hWl x hx)).comp (tendsto_single (y := x)))
      ((h x hx hb).comp (tendsto_single (y := x)))
  intro x₀ h0 _
  have h2 : formVal f W x₀ = 0 := by
    have h3 : Tendsto (formVal f W) (𝓝[≠] x₀) (𝓝 (formVal f W x₀)) :=
      ((analyticOnNhd_formSum hWa x₀ h0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h3.congr' ?_) tendsto_const_nhds
    have h4 : ((bad.erase x₀ : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 x₀ :=
      (bad.erase x₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h4, nhdsWithin_le_nhds (lt_mem_nhds h0),
      self_mem_nhdsWithin] with x hx h5 h6
    exact h1 x h5 fun h7 => hx (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h6, h7⟩))
  have h3 := tendsto_formSum (V := extVal (fun j => one (label j)) K) (W := fun j => W j x₀)
    (f := f) (hWl x₀ h0)
  rwa [show f.sum (fun l => evp l x₀) (fun j => W j x₀) = 0 from h2] at h3

end QED.FourLoop.LoopB.Passage

end
