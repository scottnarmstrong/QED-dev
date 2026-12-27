/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gaussian integrals over two momenta and the displacement of the contour

The integral of `exp (-u . x)` over pairs of momenta, `x` being the five letters, is
`π⁴ det⁻² exp (-adj/det)` for every admissible coefficient vector `u`. The same holds for the
letters at displaced momenta. Products of letters are produced by derivatives with respect to `u`,
so the displacement is also allowed in front of every product of letters.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Gauss
noncomputable section

/-- The coefficient vectors with a positive definite quadratic part. -/
def Adm (v : Fin 5 → ℝ) : Prop := 0 < v 0 ∧ 0 < v 1 ∧ 0 < det₂ v

/-- The pairing of coefficients and letters. -/
def pair (v : Fin 5 → ℝ) (x : Letters) : ℂ := ∑ i, (v i : ℂ) * x i

/-- The integrand with displaced letters. -/
def dens (κ μ : ℝ) (l : List (Fin 5)) (v : Fin 5 → ℝ) (k : Vec4 × Vec4) : ℂ :=
  mono l (tilt κ μ (letters k)) * Complex.exp (-pair v (tilt κ μ (letters k)))

/-- The size of a pair of momenta. -/
def size (k : Vec4 × Vec4) : ℝ := 1 + ‖k.1‖ ^ 2 + ‖k.2‖ ^ 2

theorem size_ge (k : Vec4 × Vec4) : 1 ≤ size k := by
  have h₁ := sq_nonneg (‖k.1‖)
  have h₂ := sq_nonneg (‖k.2‖)
  unfold size
  linarith

theorem adm_coefficient {p : Fin 5 → ℝ} (h₀ : 0 ≤ p 0) (h₁ : 0 ≤ p 1) (h₂ : 0 ≤ p 2)
    (h₃ : 0 < p 3) (h₄ : 0 < p 4) : Adm (coefficient p) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [det₂, coefficient, Matrix.cons_val, Fin.isValue]
  · positivity
  · positivity
  · have : 0 < p 0 * p 2 + p 0 * p 1 + p 0 * p 4 + p 1 * p 2 + p 1 * p 4 + p 3 * p 2 + p 3 * p 1 +
      p 3 * p 4 := by positivity
    nlinarith

theorem tilt_zero (x : Letters) : tilt 0 0 x = x := by
  funext i
  fin_cases i <;> simp [tilt]

/-- The coefficients after the displacement. -/
def moved (κ μ : ℝ) (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![v 0, v 1, v 2, v 3 - κ * v 0 - μ * v 2, v 4 - μ * v 1 - κ * v 2]

/-- The constant produced by the displacement. -/
def rest (κ μ : ℝ) (v : Fin 5 → ℝ) : ℝ :=
  2 * κ * v 3 + 2 * μ * v 4 - v 0 * κ ^ 2 - v 1 * μ ^ 2 - 2 * κ * μ * v 2

theorem pair_tilt (κ μ : ℝ) (v : Fin 5 → ℝ) (x : Letters) :
    pair v (tilt κ μ x) = pair (moved κ μ v) x + (rest κ μ v : ℂ) := by
  simp only [pair, Fin.sum_univ_five, tilt, moved, rest, Matrix.cons_val, Fin.isValue]
  push_cast
  ring

theorem adm_moved {κ μ : ℝ} {v : Fin 5 → ℝ} (h : Adm v) : Adm (moved κ μ v) := h

theorem pair_re (v : Fin 5 → ℝ) (k : Vec4 × Vec4) : (pair v (letters k)).re =
    v 0 * ‖k.1‖ ^ 2 + v 1 * ‖k.2‖ ^ 2 + v 2 * (2 * inner ℝ k.1 k.2) := by
  simp only [pair, Fin.sum_univ_five, letters, Matrix.cons_val, Fin.isValue, Complex.add_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  simp

/-- The quadratic form is bounded below by the squares of the momenta. -/
theorem coercive {v : Fin 5 → ℝ} (h : Adm v) : ∃ ε > 0, ∀ k : Vec4 × Vec4,
    ε * (‖k.1‖ ^ 2 + ‖k.2‖ ^ 2) ≤ (pair v (letters k)).re := by
  obtain ⟨h₀, h₁, hd⟩ := h
  have hs : 0 < v 0 + v 1 := by positivity
  refine ⟨det₂ v / (v 0 + v 1), by positivity, fun k => ?_⟩
  rw [pair_re]
  set ε := det₂ v / (v 0 + v 1) with hε
  have he : ε * (v 0 + v 1) = v 0 * v 1 - v 2 ^ 2 := by rw [hε, div_mul_cancel₀ _ hs.ne']; rfl
  have hp : 0 < v 0 - ε := by
    have : (v 0 - ε) * (v 0 + v 1) = v 0 ^ 2 + v 2 ^ 2 := by linear_combination -he
    have h2 : 0 < (v 0 - ε) * (v 0 + v 1) := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 hs.le
  have hi := abs_real_inner_le_norm k.1 k.2
  set a := ‖k.1‖
  set b := ‖k.2‖
  set c := inner ℝ k.1 k.2
  have hc : -(|v 2| * (a * b)) ≤ v 2 * c := by
    have := mul_le_mul_of_nonneg_left hi (abs_nonneg (v 2))
    rw [← abs_mul] at this
    linarith [neg_abs_le (v 2 * c)]
  have hq : 0 ≤ (v 0 - ε) * ((v 0 - ε) * a ^ 2 + (v 1 - ε) * b ^ 2 - 2 * (|v 2| * (a * b))) := by
    have : (v 0 - ε) * ((v 0 - ε) * a ^ 2 + (v 1 - ε) * b ^ 2 - 2 * (|v 2| * (a * b))) =
        ((v 0 - ε) * a - |v 2| * b) ^ 2 + ε ^ 2 * b ^ 2 := by
      linear_combination -b ^ 2 * he - b ^ 2 * sq_abs (v 2)
    rw [this]; positivity
  have := nonneg_of_mul_nonneg_right hq hp
  linarith

/-! ### Bounds and integrability -/

/-- A bound of every displaced letter. -/
theorem letter_le (κ μ : ℝ) (k : Vec4 × Vec4) (i : Fin 5) :
    ‖tilt κ μ (letters k) i‖ ≤ 4 * (1 + |κ| + |μ|) ^ 2 * size k := by
  have ha := norm_nonneg k.1
  have hb := norm_nonneg k.2
  have hi := abs_real_inner_le_norm k.1 k.2
  have h₁ : |k.1 0| ≤ ‖k.1‖ := by simpa using PiLp.norm_apply_le k.1 0
  have h₂ : |k.2 0| ≤ ‖k.2‖ := by simpa using PiLp.norm_apply_le k.2 0
  have hκ := abs_nonneg κ
  have hμ := abs_nonneg μ
  have hs := size_ge k
  have x₀ : ‖letters k 0‖ ≤ size k := by
    simp only [letters, Matrix.cons_val, Fin.isValue, Complex.norm_real, norm_eq_abs, size]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have x₁ : ‖letters k 1‖ ≤ size k := by
    simp only [letters, Matrix.cons_val, Fin.isValue, Complex.norm_real, norm_eq_abs, size]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have x₂ : ‖letters k 2‖ ≤ size k := by
    simp only [letters, Matrix.cons_val, Fin.isValue, Complex.norm_real, norm_eq_abs, size,
      abs_mul, abs_two]
    nlinarith [sq_nonneg (‖k.1‖ - ‖k.2‖)]
  have x₃ : ‖letters k 3‖ ≤ size k := by
    simp only [letters, Matrix.cons_val, Fin.isValue, Complex.norm_real, norm_eq_abs, size,
      norm_mul, Complex.norm_I, Complex.norm_ofNat]
    nlinarith [sq_nonneg (‖k.1‖ - 1)]
  have x₄ : ‖letters k 4‖ ≤ size k := by
    simp only [letters, Matrix.cons_val, Fin.isValue, Complex.norm_real, norm_eq_abs, size,
      norm_mul, Complex.norm_I, Complex.norm_ofNat]
    nlinarith [sq_nonneg (‖k.2‖ - 1)]
  have key : ∀ (y : ℂ) (c d e : ℝ), ‖y‖ ≤ (1 + c + d + e) * size k → 0 ≤ c → 0 ≤ d → 0 ≤ e →
      c ≤ 2 * |κ| + 2 * |μ| → d ≤ 2 * |κ| + 2 * |μ| → e ≤ 2 * (|κ| + |μ|) ^ 2 →
      ‖y‖ ≤ 4 * (1 + |κ| + |μ|) ^ 2 * size k := fun y c d e h _ _ _ h₁ h₂ h₃ =>
    h.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hκ hμ]) (by linarith))
  have sm : ∀ r : ℝ, 0 ≤ r → r ≤ r * size k := fun r hr => by nlinarith
  fin_cases i <;> simp only [tilt, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · refine key _ |κ| 0 (|κ| ^ 2) ?_ hκ le_rfl (by positivity) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg hκ hμ])
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left x₃ hκ, sm (|κ| ^ 2) (by positivity)]
  · refine key _ |μ| 0 (|μ| ^ 2) ?_ hμ le_rfl (by positivity) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg hκ hμ])
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left x₄ hμ, sm (|μ| ^ 2) (by positivity)]
  · refine key _ |μ| |κ| (2 * |κ| * |μ|) ?_ hμ hκ (by positivity) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg hκ hμ])
    refine (norm_sub_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_)
    simp only [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left x₃ hμ, mul_le_mul_of_nonneg_left x₄ hκ,
      sm (2 * |κ| * |μ|) (by positivity)]
  · refine key _ (2 * |κ|) 0 0 ?_ (by positivity) le_rfl le_rfl (by linarith) (by linarith)
      (by positivity)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_ofNat]
    nlinarith [sm (2 * |κ|) (by positivity)]
  · refine key _ (2 * |μ|) 0 0 ?_ (by positivity) le_rfl le_rfl (by linarith) (by linarith)
      (by positivity)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, norm_eq_abs, Complex.norm_ofNat]
    nlinarith [sm (2 * |μ|) (by positivity)]

theorem mono_le {C : ℝ} {x : Letters} (h : ∀ i, ‖x i‖ ≤ C) (l : List (Fin 5)) :
    ‖mono l x‖ ≤ C ^ l.length := by
  induction l with
  | nil => simp [mono]
  | cons i l ih =>
    have : mono (i :: l) x = x i * mono l x := by simp [mono]
    rw [this, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h i) ih (norm_nonneg _) ((norm_nonneg _).trans (h i))

theorem letters_cont (i : Fin 5) : Continuous fun k => letters k i := by
  fin_cases i <;> simp only [letters, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem tilt_cont (κ μ : ℝ) (i : Fin 5) : Continuous fun k => tilt κ μ (letters k) i := by
  have x₀ := letters_cont 0
  have x₁ := letters_cont 1
  have x₂ := letters_cont 2
  have x₃ := letters_cont 3
  have x₄ := letters_cont 4
  fin_cases i <;> simp only [tilt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val] <;> fun_prop

theorem dens_cont (κ μ : ℝ) (l : List (Fin 5)) (v : Fin 5 → ℝ) : Continuous (dens κ μ l v) := by
  have hm : Continuous fun k => mono l (tilt κ μ (letters k)) := by
    induction l with
    | nil => simpa [mono] using continuous_const
    | cons i l ih =>
      simp only [mono, List.map_cons, List.prod_cons]
      exact (tilt_cont κ μ i).mul ih
  have hp : Continuous fun k => pair v (tilt κ μ (letters k)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (tilt_cont κ μ i)
  exact hm.mul (Complex.continuous_exp.comp hp.neg)

/-- Powers of the size times a Gaussian are integrable. -/
theorem size_integrable (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun k : Vec4 × Vec4 => size k ^ n * exp (-ε * size k) := by
  have hg : ∀ b : ℝ, 0 < b → Integrable fun v : Vec4 => exp (-b * ‖v‖ ^ 2) := fun b hb => by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec4) (b := (b : ℂ))
      (by simpa using hb) 0 0).norm
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    norm_cast
  have h2 := ((hg (ε / 2) (by positivity)).mul_prod (hg (ε / 2) (by positivity))).const_mul
    (n.factorial / (ε / 2) ^ n * exp (-(ε / 2)))
  refine h2.mono' (by unfold size; fun_prop) (ae_of_all _ fun k => ?_)
  have hs : 0 ≤ size k := zero_le_one.trans (size_ge k)
  rw [norm_of_nonneg (by positivity)]
  have h := pow_div_factorial_le_exp (ε / 2 * size k) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have hx : exp (-(ε / 2)) * (exp (-(ε / 2) * ‖k.1‖ ^ 2) * exp (-(ε / 2) * ‖k.2‖ ^ 2)) =
      exp (ε / 2 * size k) * exp (-ε * size k) := by
    simp only [← exp_add, size]; congr 1; ring
  calc size k ^ n * exp (-ε * size k)
      ≤ (exp (ε / 2 * size k) * n.factorial / (ε / 2) ^ n) * exp (-ε * size k) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = _ := by rw [mul_assoc _ (exp (-(ε / 2))), hx]; ring

/-- One bound for all coefficient vectors near an admissible one, along a coordinate. -/
theorem dominated (κ μ : ℝ) {v : Fin 5 → ℝ} (h : Adm v) (j : Fin 5) (l : List (Fin 5)) :
    ∃ δ > 0, ∃ g : Vec4 × Vec4 → ℝ, Integrable g ∧
      ∀ k, ∀ x ∈ Metric.ball (v j) δ, ‖dens κ μ l (Function.update v j x) k‖ ≤ g k := by
  obtain ⟨ε, hε, hc⟩ := coercive (adm_moved (κ := κ) (μ := μ) h)
  set C := 4 * (1 + |κ| + |μ|) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨ε / (2 * C), by positivity, fun k => C ^ l.length * exp (ε - rest κ μ v) *
    (size k ^ l.length * exp (-(ε / 2) * size k)),
    (size_integrable _ (by positivity)).const_mul _, fun k x hx => ?_⟩
  have hs := size_ge k
  have hl := letter_le κ μ k
  have hp : pair (Function.update v j x) (tilt κ μ (letters k)) =
      pair v (tilt κ μ (letters k)) + ((x - v j : ℝ) : ℂ) * tilt κ μ (letters k) j := by
    unfold pair
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => (v i : ℂ) * tilt κ μ (letters k) i)
        (Finset.mem_univ j), Finset.sum_congr rfl (g := fun i => (v i : ℂ) * tilt κ μ (letters k) i)
        fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    simp only [Function.update_self]
    push_cast
    ring
  have hr : ε * size k - ε + rest κ μ v - ε / 2 * size k ≤
      (pair (Function.update v j x) (tilt κ μ (letters k))).re := by
    rw [hp, pair_tilt, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have h₁ := hc k
    have h₂ : |(x - v j) * (tilt κ μ (letters k) j).re| ≤ ε / 2 * size k := by
      rw [abs_mul]
      calc _ ≤ ε / (2 * C) * (C * size k) := by
            refine mul_le_mul ?_ ((Complex.abs_re_le_norm _).trans (hl j)) (abs_nonneg _)
              (by positivity)
            rw [Metric.mem_ball, Real.dist_eq] at hx
            exact hx.le
        _ = _ := by field_simp
    have h₃ := neg_abs_le ((x - v j) * (tilt κ μ (letters k) j).re)
    have h₄ : ε * size k = ε + ε * (‖k.1‖ ^ 2 + ‖k.2‖ ^ 2) := by unfold size; ring
    linarith
  rw [dens, norm_mul, Complex.norm_exp, Complex.neg_re]
  calc _ ≤ (C * size k) ^ l.length * exp (-(ε * size k - ε + rest κ μ v - ε / 2 * size k)) :=
        mul_le_mul (mono_le hl l) (exp_le_exp.mpr (neg_le_neg hr)) (exp_pos _).le (by positivity)
    _ = _ := by
        have : -(ε * size k - ε + rest κ μ v - ε / 2 * size k) =
          (ε - rest κ μ v) + -(ε / 2) * size k := by ring
        rw [this, exp_add, mul_pow]; ring

theorem dens_integrable (κ μ : ℝ) {v : Fin 5 → ℝ} (h : Adm v) (l : List (Fin 5)) :
    Integrable (dens κ μ l v) := by
  obtain ⟨δ, hδ, g, hg, hb⟩ := dominated κ μ h 0 l
  refine hg.mono' (dens_cont κ μ l v).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  simpa using hb k (v 0) (Metric.mem_ball_self hδ)

/-- A derivative in the coefficients produces one more letter. -/
theorem dens_deriv (κ μ : ℝ) {v : Fin 5 → ℝ} (h : Adm v) (j : Fin 5) (l : List (Fin 5)) :
    HasDerivAt (fun x => ∫ k, dens κ μ l (Function.update v j x) k)
      (-∫ k, dens κ μ (j :: l) v k) (v j) := by
  obtain ⟨δ, hδ, g, hg, hb⟩ := dominated κ μ h j (j :: l)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x k => dens κ μ l (Function.update v j x) k)
    (F' := fun x k => -dens κ μ (j :: l) (Function.update v j x) k)
    (x₀ := v j) (bound := g) (Metric.ball_mem_nhds _ hδ)
    (Eventually.of_forall fun x => (dens_cont κ μ l _).aestronglyMeasurable)
    (by simpa using dens_integrable κ μ h l)
    (dens_cont κ μ _ _).neg.aestronglyMeasurable
    (ae_of_all _ fun k x hx => by rw [norm_neg]; exact hb k x hx) hg
    (ae_of_all _ fun k x _ => ?_)).2
  · simpa [integral_neg] using this
  · have hp : HasDerivAt (fun y => pair (Function.update v j y) (tilt κ μ (letters k)))
        (tilt κ μ (letters k) j) x := by
      unfold pair
      have : ∀ i ∈ Finset.univ, HasDerivAt
          (fun y => ((Function.update v j y i : ℝ) : ℂ) * tilt κ μ (letters k) i)
          (if i = j then tilt κ μ (letters k) i else 0) x := fun i _ => by
        by_cases hi : i = j
        · subst hi
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (tilt κ μ (letters k) i)
        · simpa [Function.update_of_ne hi, hi] using hasDerivAt_const x _
      simpa using HasDerivAt.fun_sum this
    have := (hp.neg.cexp).const_mul (mono l (tilt κ μ (letters k)))
    refine this.congr_deriv ?_
    simp only [dens, mono, List.map_cons, List.prod_cons, Pi.neg_apply]
    ring

/-! ### The Gaussian integral without letters -/

theorem single {b : ℝ} (hb : 0 < b) (c : Fin 4 → ℂ) :
    ∫ v : Vec4, Complex.exp (-(b : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) + ∑ i, c i * (v i : ℂ)) =
      ((π / b : ℝ) : ℂ) ^ 2 * Complex.exp ((∑ i, c i ^ 2) / (4 * b)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (b := (b : ℂ)) (by simpa using hb) c
  simp only [Fintype.card_fin] at h
  rw [show ((4 : ℕ) / 2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at h
  simp only [EuclideanSpace.real_norm_sq_eq]
  push_cast
  exact h

theorem adm_iff_det {v : Fin 5 → ℝ} (h : Adm v) : 0 < v 0 - v 2 ^ 2 / v 1 := by
  have h₁ := h.2.1
  have : v 0 - v 2 ^ 2 / v 1 = det₂ v / v 1 := by unfold det₂; field_simp
  rw [this]; exact div_pos h.2.2 h₁

theorem square_out {a b c d e D : ℂ} (hb : b ≠ 0) (hD : D ≠ 0) (h : D = a * b - e ^ 2) :
    -d ^ 2 / b + -4 * (c - e * d / b) ^ 2 / (4 * (D / b)) =
      -((b * c ^ 2 - 2 * e * c * d + a * d ^ 2) / D) := by
  have ha : a = (D + e ^ 2) / b := by rw [h]; field_simp; ring
  rw [ha]
  field_simp
  ring

/-- The Gaussian integral of two momenta. -/
theorem base {v : Fin 5 → ℝ} (h : Adm v) : ∫ k, Complex.exp (-pair v (letters k)) =
    ((π ^ 4 / det₂ v ^ 2 * exp (-(adj₂ v / det₂ v)) : ℝ) : ℂ) := by
  have h₁ := h.2.1
  have hd := h.2.2
  have hq := adm_iff_det h
  have hi : Integrable fun k => Complex.exp (-pair v (letters k)) :=
    (dens_integrable 0 0 h []).congr (ae_of_all _ fun k => by simp [dens, mono, tilt_zero])
  have hv : (v 1 : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have inner (k : Vec4) : ∫ l : Vec4, Complex.exp (-pair v (letters (k, l))) =
      ((π / v 1 : ℝ) : ℂ) ^ 2 * Complex.exp (-(v 4 : ℂ) ^ 2 / v 1) *
        Complex.exp (-((v 0 - v 2 ^ 2 / v 1 : ℝ) : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) + ∑ i, (Pi.single 0
          (-2 * Complex.I * (v 3 - v 2 * v 4 / v 1)) : Fin 4 → ℂ) i * (k i : ℂ)) := by
    have := single h₁ fun i => -2 * (v 2 : ℂ) * k i - (Pi.single 0 (2 * Complex.I * v 4) :
      Fin 4 → ℂ) i
    have hn : ((‖k‖ ^ 2 : ℝ) : ℂ) = ∑ i, (k i : ℂ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
    calc _ = Complex.exp (-(v 0 : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) - 2 * Complex.I * v 3 * k 0) *
          ∫ l : Vec4, Complex.exp (-(v 1 : ℂ) * ((‖l‖ ^ 2 : ℝ) : ℂ) + ∑ i,
            (-2 * (v 2 : ℂ) * k i - (Pi.single 0 (2 * Complex.I * v 4) : Fin 4 → ℂ) i) *
              (l i : ℂ)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun l => ?_)
          simp only [← Complex.exp_add]
          congr 1
          simp only [pair, Fin.sum_univ_five, letters, Matrix.cons_val, Fin.isValue,
            Fin.sum_univ_four, PiLp.inner_apply, Pi.single_apply, RCLike.inner_apply, conj_trivial]
          push_cast
          ring
      _ = _ := by
          rw [this, mul_left_comm, mul_assoc (((π / v 1 : ℝ) : ℂ) ^ 2), ← Complex.exp_add,
            ← Complex.exp_add]
          congr 2
          rw [hn]
          simp only [Fin.sum_univ_four, Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_true,
            ite_false]
          push_cast
          field_simp
          linear_combination (4 * (v 4 : ℂ) ^ 2) * Complex.I_sq
  simp only [inner]
  rw [integral_const_mul, single hq]
  simp only [Fin.sum_univ_four, Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  have hD : (v 0 * v 1 - v 2 ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ : ((v 0 - v 2 ^ 2 / v 1 : ℝ) : ℂ) = (v 0 * v 1 - v 2 ^ 2) / v 1 := by
    push_cast; field_simp
  have e₁ : ((π / v 1 : ℝ) : ℂ) ^ 2 * ((π / (v 0 - v 2 ^ 2 / v 1) : ℝ) : ℂ) ^ 2 =
      ((π ^ 4 / det₂ v ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div π (v 0 - v 2 ^ 2 / v 1), hQ]
    unfold det₂
    push_cast
    field_simp
  rw [mul_mul_mul_comm, e₁, ← Complex.exp_add]
  push_cast
  congr 2
  rw [show (v 0 - v 2 ^ 2 / v 1 : ℂ) = (v 0 * v 1 - v 2 ^ 2) / v 1 by field_simp]
  have hI : (-2 * Complex.I * (v 3 - v 2 * v 4 / v 1)) ^ 2 =
      -4 * (v 3 - v 2 * v 4 / v 1 : ℂ) ^ 2 := by
    linear_combination (4 * (v 3 - v 2 * v 4 / v 1 : ℂ) ^ 2) * Complex.I_sq
  rw [hI]
  unfold det₂ adj₂
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact square_out hv hD rfl

/-- The displacement does not change the Gaussian integral. -/
theorem base_tilt (κ μ : ℝ) {v : Fin 5 → ℝ} (h : Adm v) :
    ∫ k, dens κ μ [] v k = ((π ^ 4 / det₂ v ^ 2 * exp (-(adj₂ v / det₂ v)) : ℝ) : ℂ) := by
  have hd := h.2.2.ne'
  have (k : Vec4 × Vec4) : dens κ μ [] v k =
      Complex.exp (-pair (moved κ μ v) (letters k)) * ((exp (-rest κ μ v) : ℝ) : ℂ) := by
    rw [dens, pair_tilt, neg_add, Complex.exp_add]
    simp [mono]
  simp only [this]
  rw [integral_mul_const, base (adm_moved h), ← Complex.ofReal_mul, mul_assoc, ← exp_add]
  have hm : det₂ (moved κ μ v) = det₂ v := rfl
  rw [hm]
  have ha : adj₂ (moved κ μ v) = adj₂ v - rest κ μ v * det₂ v := by
    simp only [adj₂, det₂, moved, rest, Matrix.cons_val, Fin.isValue]
    ring
  rw [ha]
  congr 4
  field_simp
  ring

theorem adm_near {v : Fin 5 → ℝ} (h : Adm v) (j : Fin 5) :
    ∀ᶠ x in 𝓝 (v j), Adm (Function.update v j x) := by
  have hc (i : Fin 5) : ContinuousAt (fun x => Function.update v j x i) (v j) :=
    have : Continuous fun x => Function.update v j x := continuous_const.update j continuous_id
    ((continuous_apply i).comp this).continuousAt
  have hs (i : Fin 5) : Function.update v j (v j) i = v i := by rw [Function.update_eq_self]
  have h₀ := (hc 0).eventually (lt_mem_nhds (a := (0 : ℝ)) (lt_of_lt_of_eq h.1 (hs 0).symm))
  have h₁ := (hc 1).eventually (lt_mem_nhds (a := (0 : ℝ)) (lt_of_lt_of_eq h.2.1 (hs 1).symm))
  have h₂ := (((hc 0).mul (hc 1)).sub ((hc 2).pow 2)).eventually
    (lt_mem_nhds (a := (0 : ℝ)) (by simpa [det₂] using h.2.2))
  filter_upwards [h₀, h₁, h₂] with x a b c using ⟨a, b, c⟩

/-- The displacement of the contour in front of a product of letters. -/
theorem shift (κ μ : ℝ) (l : List (Fin 5)) : ∀ {v : Fin 5 → ℝ}, Adm v →
    ∫ k, dens κ μ l v k = ∫ k, dens 0 0 l v k := by
  induction l with
  | nil => intro v h; rw [base_tilt κ μ h, base_tilt 0 0 h]
  | cons j l ih =>
    intro v h
    have h₁ := dens_deriv κ μ h j l
    have h₂ := dens_deriv 0 0 h j l
    have he : (fun x => ∫ k, dens κ μ l (Function.update v j x) k) =ᶠ[𝓝 (v j)]
        fun x => ∫ k, dens 0 0 l (Function.update v j x) k :=
      (adm_near h j).mono fun x hx => ih hx
    exact neg_injective (h₁.unique (h₂.congr_of_eventuallyEq he))

theorem gaussian_eq (l : List (Fin 5)) (p : Fin 5 → ℝ) :
    gaussian l p = ((π ^ 4)⁻¹ : ℝ) * ∫ k, dens 0 0 l (coefficient p) k := by
  unfold gaussian dens
  congr 2
  funext k
  rw [tilt_zero]
  congr 3
  simp only [pair, Fin.sum_univ_five, phase, coefficient, Matrix.cons_val, Fin.isValue, lineA,
    lineB, lineC]
  push_cast
  ring

/-- Completing the square: the exponent at the displaced momenta. -/
theorem pair_square {u : Fin 5 → ℝ} (h : Adm u) (x : Letters) :
    pair u (tilt (shift₁ u) (shift₂ u) x) =
      (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) + ((adj₂ u / det₂ u : ℝ) : ℂ) := by
  have hd := h.2.2.ne'
  have e₁ : u 3 - shift₁ u * u 0 - shift₂ u * u 2 = 0 := by
    unfold shift₁ shift₂; field_simp; unfold det₂; ring
  have e₂ : u 4 - shift₂ u * u 1 - shift₁ u * u 2 = 0 := by
    unfold shift₁ shift₂; field_simp; unfold det₂; ring
  have e₃ : rest (shift₁ u) (shift₂ u) u = adj₂ u / det₂ u := by
    have : adj₂ u / det₂ u = shift₁ u * u 3 + shift₂ u * u 4 := by
      unfold adj₂ shift₁ shift₂; field_simp; ring
    rw [this, rest]
    linear_combination shift₁ u * e₁ + shift₂ u * e₂
  rw [pair_tilt, e₃]
  simp only [pair, Fin.sum_univ_five, moved, Matrix.cons_val, Fin.isValue, e₁, e₂]
  push_cast
  ring

/-- The displaced form of the Gaussian integral, for products of any number of letters. -/
theorem gaussian_shift {p : Fin 5 → ℝ} (h : Adm (coefficient p)) (l : List (Fin 5)) :
    gaussian l p = ((π ^ 4)⁻¹ * exp (-energy p) : ℝ) * ∫ k : Vec4 × Vec4,
      mono l (tilt (shift₁ (coefficient p)) (shift₂ (coefficient p)) (letters k)) *
        Complex.exp (-(coefficient p 0 * letters k 0 + coefficient p 1 * letters k 1 +
          coefficient p 2 * letters k 2)) := by
  rw [gaussian_eq, ← shift (shift₁ (coefficient p)) (shift₂ (coefficient p)) l h,
    Complex.ofReal_mul, mul_assoc, ← integral_const_mul (exp (-energy p) : ℂ)]
  congr 2
  funext k
  rw [dens, pair_square h, neg_add, Complex.exp_add, energy]
  push_cast
  ring
end
end QED.ChainPilot.Twin.Space.Gauss

namespace QED.ChainPilot.Twin.Space

/-- Completing the square, with the contour displaced along the external momentum. -/
theorem gaussShift : GaussShift := fun _ h₀ h₁ h₂ h₃ h₄ l _ =>
  Gauss.gaussian_shift (Gauss.adm_coefficient h₀ h₁ h₂ h₃ h₄) l
end QED.ChainPilot.Twin.Space
end
