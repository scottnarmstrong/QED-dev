/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Absolute convergence in the momenta

One electron line is bounded separately for large and for small momenta. A lemma on three
exponents then reduces every monomial to products of integrable functions of two independent
momenta among `k`, `l` and `k + l`. The conditions on the exponents are decidable.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Tame
noncomputable section
variable {k : Vec4} {z : Vec4 × Vec4} {a b c x : ℝ} {i j n m p q r g e P E : ℕ}

/-! ### One electron line -/

/-- An electron line as a function of its photon momentum. -/
def line (k : Vec4) : ℂ := ((‖k‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((k 0 : ℝ) : ℂ)

theorem lineA_eq (z : Vec4 × Vec4) : lineA (letters z) = line z.1 := rfl
theorem lineB_eq (z : Vec4 × Vec4) : lineB (letters z) = line z.2 := rfl
theorem lineC_eq (z : Vec4 × Vec4) : lineC (letters z) = line (z.1 + z.2) := by
  simp only [lineC, letters, line, Fin.isValue, Matrix.cons_val, norm_add_sq_real, PiLp.add_apply]
  push_cast
  ring

theorem line_re (k : Vec4) : (line k).re = ‖k‖ ^ 2 := by
  rw [line, Complex.add_re, Complex.ofReal_re]
  simp
theorem line_im (k : Vec4) : (line k).im = 2 * k 0 := by
  rw [line, Complex.add_im, Complex.ofReal_im]
  simp

theorem square_le (k : Vec4) : ‖k‖ ^ 2 ≤ ‖line k‖ :=
  (line_re k).symm.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem coord_le (k : Vec4) : 2 * |k 0| ≤ ‖line k‖ := by
  have h := Complex.abs_im_le_norm (line k)
  rwa [line_im, abs_mul, abs_two] at h

theorem line_ne (h : k ≠ 0) : line k ≠ 0 := fun e => by
  have h' := line_re k
  rw [e, Complex.zero_re] at h'
  exact (pow_pos (norm_pos_iff.mpr h) 2).ne h'

theorem coord_norm (k : Vec4) (i : Fin 4) : |k i| ≤ ‖k‖ := PiLp.norm_apply_le k i

theorem line_upper (k : Vec4) : ‖line k‖ ≤ ‖k‖ ^ 2 + 2 * ‖k‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simpa using coord_norm k 0

theorem line_cont : Continuous line := by unfold line; fun_prop

/-- One plus the length. -/
def size (k : Vec4) : ℝ := 1 + ‖k‖

theorem size_one (k : Vec4) : 1 ≤ size k := le_add_of_nonneg_right (norm_nonneg _)
theorem size_pos (k : Vec4) : 0 < size k := zero_lt_one.trans_le (size_one k)
theorem size_cont : Continuous size := by unfold size; fun_prop

/-- The size of the singularity of the reciprocal square root of a line, at least one. -/
def cap (k : Vec4) : ℝ := max 1 (√‖line k‖)⁻¹

theorem cap_one (k : Vec4) : 1 ≤ cap k := le_max_left _ _

/-- The singular part of the square of a propagator. -/
def spike (k : Vec4) : ℝ := (Metric.ball (0 : Vec4) 1).indicator (fun k => (‖line k‖ ^ 2)⁻¹) k

theorem spike_nn (k : Vec4) : 0 ≤ spike k := indicator_nonneg (fun _ _ => by positivity) _

theorem cap_le (k : Vec4) : cap k ^ 4 ≤ 2 + spike k := by
  have hs : √‖line k‖ ^ 4 = ‖line k‖ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (norm_nonneg _)]
  by_cases h : ‖k‖ < 1
  · rw [spike, indicator_of_mem (by simpa using h), ← hs, ← inv_pow, cap]
    rcases max_cases 1 (√‖line k‖)⁻¹ with ⟨he, -⟩ | ⟨he, -⟩
    · rw [he, one_pow]
      have : 0 ≤ (√‖line k‖)⁻¹ ^ 4 := by positivity
      linarith
    · rw [he]
      linarith
  · have h₁ : 1 ≤ √‖line k‖ :=
      Real.one_le_sqrt.mpr ((one_le_pow₀ (not_lt.mp h)).trans (square_le k))
    rw [cap, max_eq_left (inv_le_one_of_one_le₀ h₁), one_pow]
    linarith [spike_nn k]

/-- Powers of the momentum against powers of the line, at large and at small momenta. -/
theorem line_bound (hk : k ≠ 0) (hP : P + n + m = 2 * i + g) (hE : 2 * i ≤ E + (n + 2 * m)) :
    size k ^ P * (‖k‖ ^ n * (2 * |k 0|) ^ m) ≤
      2 ^ (P + (n + 2 * m)) * (size k ^ g * ‖line k‖ ^ i * cap k ^ E) := by
  have hn := norm_nonneg k
  have h₀ : 0 ≤ 2 * |k 0| := by positivity
  have hs := size_one k
  have hc := cap_one k
  by_cases h : 1 ≤ ‖k‖
  · have h₁ : size k ≤ 2 * ‖k‖ := by unfold size; linarith
    have h₂ : 2 * |k 0| ≤ 2 * ‖k‖ := by linarith [coord_norm k 0]
    have h₃ : ‖k‖ ≤ size k := by unfold size; linarith
    calc size k ^ P * (‖k‖ ^ n * (2 * |k 0|) ^ m) ≤
          (2 * ‖k‖) ^ P * (‖k‖ ^ n * (2 * ‖k‖) ^ m) := by gcongr
      _ = 2 ^ (P + m) * (‖k‖ ^ g * (‖k‖ ^ 2) ^ i * 1 ^ E) := by
          rw [one_pow, mul_one, ← pow_mul, ← pow_add, mul_pow, mul_pow, pow_add 2]
          rw [show ‖k‖ ^ (g + 2 * i) = ‖k‖ ^ P * ‖k‖ ^ n * ‖k‖ ^ m by
            rw [← pow_add, ← pow_add, hP, add_comm]]
          ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · omega
          · exact square_le k
  · have hl : 0 < ‖line k‖ := norm_pos_iff.mpr (line_ne hk)
    have hq := sq_sqrt hl.le
    set σ := √‖line k‖ with hσ
    have hp : 0 < σ := Real.sqrt_pos.mpr hl
    have h₁ : ‖k‖ ≤ σ := Real.le_sqrt_of_sq_le (square_le k)
    have h₂ : 2 * |k 0| ≤ σ ^ 2 := hq ▸ coord_le k
    have h₃ : size k ≤ 2 := by unfold size; linarith
    have h₄ : σ ≤ 2 := by
      have := line_upper k
      exact (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
    have h₅ : 1 ≤ σ * cap k := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 σ⁻¹) hp.le
      rwa [mul_inv_cancel₀ hp.ne'] at this
    have h₆ : σ ^ (n + 2 * m) ≤ 2 ^ (n + 2 * m) * (σ ^ (2 * i) * cap k ^ E) := by
      by_cases h₇ : σ ≤ 1
      · calc σ ^ (n + 2 * m) ≤ σ ^ (n + 2 * m) * (σ * cap k) ^ E :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₅)
          _ = σ ^ (E + (n + 2 * m)) * cap k ^ E := by rw [mul_pow, pow_add]; ring
          _ ≤ σ ^ (2 * i) * cap k ^ E :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le h₇ hE) (by positivity)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      · have h₈ : 1 ≤ σ ^ (2 * i) * cap k ^ E :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (not_le.mp h₇).le) (one_le_pow₀ hc)
        exact (pow_le_pow_left₀ hp.le h₄ _).trans (le_mul_of_one_le_right (by positivity) h₈)
    calc size k ^ P * (‖k‖ ^ n * (2 * |k 0|) ^ m) ≤ 2 ^ P * (σ ^ n * (σ ^ 2) ^ m) := by gcongr
      _ = 2 ^ P * σ ^ (n + 2 * m) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ P * (2 ^ (n + 2 * m) * (σ ^ (2 * i) * cap k ^ E)) := by gcongr
      _ = 2 ^ (P + (n + 2 * m)) * (1 * ‖line k‖ ^ i * cap k ^ E) := by
          rw [pow_mul, hq, pow_add]
          ring
      _ ≤ _ := by
          gcongr
          exact one_le_pow₀ hs

/-! ### Three exponents -/

theorem ordered (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h : 10 ≤ p + q + r) (h' : 5 ≤ q + r) :
    a ^ 5 * b ^ 5 ≤ a ^ p * b ^ q * c ^ r := by
  have hb := ha.trans hab
  have h₁ : b ^ (q + r) ≤ b ^ q * c ^ r := by rw [pow_add]; gcongr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  by_cases hp : 5 ≤ p
  · exact mul_le_mul (pow_le_pow_right₀ ha hp) (pow_le_pow_right₀ hb h') (by positivity)
      (by positivity)
  · calc a ^ 5 * b ^ 5 = a ^ p * (a ^ (5 - p) * b ^ 5) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      _ ≤ a ^ p * (b ^ (5 - p) * b ^ 5) := by gcongr
      _ = a ^ p * b ^ (5 - p + 5) := by rw [pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) (by positivity)

/-- Three factors are controlled by the products of two of them. -/
theorem spread (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : 10 ≤ p + q + r) (h₁ : 5 ≤ p + q)
    (h₂ : 5 ≤ p + r) (h₃ : 5 ≤ q + r) :
    (a ^ p * b ^ q * c ^ r)⁻¹ ≤
      (a ^ 5)⁻¹ * (b ^ 5)⁻¹ + (a ^ 5)⁻¹ * (c ^ 5)⁻¹ + (b ^ 5)⁻¹ * (c ^ 5)⁻¹ := by
  have x₁ : 0 ≤ (a ^ 5)⁻¹ * (b ^ 5)⁻¹ := by positivity
  have x₂ : 0 ≤ (a ^ 5)⁻¹ * (c ^ 5)⁻¹ := by positivity
  have x₃ : 0 ≤ (b ^ 5)⁻¹ * (c ^ 5)⁻¹ := by positivity
  have hi {u v w : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : u ^ 5 * v ^ 5 ≤ w) :
      w⁻¹ ≤ (u ^ 5)⁻¹ * (v ^ 5)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hw
  rcases le_total a b with ab | ab <;> rcases le_total b c with bc | bc <;>
    rcases le_total a c with ac | ac
  · linarith [hi ha hb (ordered (p := p) (q := q) (r := r) ha ab bc (by omega) (by omega))]
  · linarith [hi ha hb (ordered (p := p) (q := q) (r := r) ha ab bc (by omega) (by omega))]
  · have := hi ha hc (ordered (p := p) (q := r) (r := q) ha ac bc (by omega) (by omega))
    rw [show a ^ p * c ^ r * b ^ q = a ^ p * b ^ q * c ^ r by ring] at this
    linarith
  · have := hi hc ha (ordered (p := r) (q := p) (r := q) hc ac ab (by omega) (by omega))
    rw [show c ^ r * a ^ p * b ^ q = a ^ p * b ^ q * c ^ r by ring] at this
    linarith
  · have := hi hb ha (ordered (p := q) (q := p) (r := r) hb ab ac (by omega) (by omega))
    rw [show b ^ q * a ^ p * c ^ r = a ^ p * b ^ q * c ^ r by ring] at this
    linarith
  · have := hi hb hc (ordered (p := q) (q := r) (r := p) hb bc ac (by omega) (by omega))
    rw [show b ^ q * c ^ r * a ^ p = a ^ p * b ^ q * c ^ r by ring] at this
    linarith
  · have := hi hc hb (ordered (p := r) (q := q) (r := p) hc bc ab (by omega) (by omega))
    rw [show c ^ r * b ^ q * a ^ p = a ^ p * b ^ q * c ^ r by ring] at this
    linarith
  · have := hi hc hb (ordered (p := r) (q := q) (r := p) hc bc ab (by omega) (by omega))
    rw [show c ^ r * b ^ q * a ^ p = a ^ p * b ^ q * c ^ r by ring] at this
    linarith

/-! ### The integrable majorant -/

theorem abs_power_int {s : ℝ} (hs : -1 < s) :
    Integrable ((Icc (-1 : ℝ) 1).indicator fun x => |x| ^ s) := by
  have h : IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' hs).congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    simp only [abs_of_pos hx.1]
  have h' : IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-1) 0 := by
    have := (h.comp_sub_left 0).symm
    simpa using this
  rw [integrable_indicator_iff measurableSet_Icc, integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (h'.trans h)

/-- The exponents of the coordinates in the bound for the square of a propagator. -/
def share (i : Fin 4) : ℝ := if i = 0 then -(3 / 4) else -(5 / 6)

theorem spike_coord (hk : ∀ i, k i ≠ 0) :
    spike k ≤ ∏ i, (Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ share i) (k i) := by
  have hf (i : Fin 4) (x : ℝ) : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ share i) x :=
    indicator_nonneg (fun _ _ => by positivity) _
  rw [spike]
  by_cases h : k ∈ Metric.ball (0 : Vec4) 1
  · rw [indicator_of_mem h]
    have h₁ : ‖k‖ < 1 := by simpa using h
    have hm (i : Fin 4) : k i ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((coord_norm k i).trans h₁.le)
    simp only [indicator_of_mem (hm _), Fin.prod_univ_four, share]
    have hl : 0 < ‖line k‖ := norm_pos_iff.mpr (line_ne fun e => hk 0 (by simp [e]))
    have hq := sq_sqrt hl.le
    set σ := √‖line k‖
    have hp : 0 < σ := Real.sqrt_pos.mpr hl
    have h₂ (i : Fin 4) : |k i| ≤ σ :=
      (coord_norm k i).trans (Real.le_sqrt_of_sq_le (square_le k))
    have h₃ : |k 0| ≤ σ ^ 2 := by
      rw [hq]
      linarith [coord_le k, abs_nonneg (k 0)]
    have h₄ (i : Fin 4) : σ ^ (-(5 / 6) : ℝ) ≤ |k i| ^ (-(5 / 6) : ℝ) :=
      rpow_le_rpow_of_nonpos (abs_pos.mpr (hk i)) (h₂ i) (by norm_num)
    have h₅ : (σ ^ 2) ^ (-(3 / 4) : ℝ) ≤ |k 0| ^ (-(3 / 4) : ℝ) :=
      rpow_le_rpow_of_nonpos (abs_pos.mpr (hk 0)) h₃ (by norm_num)
    have he : (‖line k‖ ^ 2)⁻¹ = (σ ^ 2) ^ (-(3 / 4) : ℝ) * σ ^ (-(5 / 6) : ℝ) *
        σ ^ (-(5 / 6) : ℝ) * σ ^ (-(5 / 6) : ℝ) := by
      rw [← hq, ← pow_mul, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hp.le, ← rpow_add hp,
        ← rpow_add hp, ← rpow_add hp, ← rpow_neg hp.le]
      norm_num
    rw [he]
    norm_num only [Fin.isValue, ite_true, ite_false, Fin.reduceEq]
    have := h₄ 1
    have := h₄ 2
    have := h₄ 3
    norm_num only at *
    gcongr
  · rw [indicator_of_notMem h]
    exact Finset.prod_nonneg fun i _ => hf i _

theorem spike_meas : Measurable spike :=
  ((line_cont.norm.pow 2).measurable.inv).indicator Metric.isOpen_ball.measurableSet

theorem spike_int : Integrable spike := by
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine (Integrable.fintype_prod (f := fun i : Fin 4 =>
    (Icc (-1 : ℝ) 1).indicator fun x => |x| ^ share i) fun i => abs_power_int ?_).mono' ?_ ?_
  · unfold share
    split_ifs <;> norm_num
  · exact (spike_meas.comp (MeasurableEquiv.toLp 2 _).measurable).aestronglyMeasurable
  · have h : ∀ᵐ x : Fin 4 → ℝ, ∀ i, x i ≠ 0 := ae_all_iff.mpr fun i =>
      Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) i 0
    filter_upwards [h] with x hx
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (spike_nn _)]
    exact spike_coord hx

/-- An integrable function of one momentum. -/
def tame (k : Vec4) : ℝ := (size k ^ 5)⁻¹ + spike k

theorem tame_nn (k : Vec4) : 0 ≤ tame k :=
  add_nonneg (inv_nonneg.mpr (pow_nonneg (size_pos k).le 5)) (spike_nn k)

theorem tame_int : Integrable tame := by
  refine Integrable.add ?_ spike_int
  have h := integrable_one_add_norm (E := Vec4) (μ := volume) (r := 5)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (.of_forall fun k => ?_)
  change (1 + ‖k‖) ^ (-5 : ℝ) = ((1 + ‖k‖) ^ 5)⁻¹
  rw [rpow_neg (by positivity)]
  exact congrArg _ (rpow_natCast (1 + ‖k‖) 5)

/-- The majorant for a pair of momenta. -/
def bulk (z : Vec4 × Vec4) : ℝ :=
  tame z.1 * tame z.2 + tame z.1 * tame (z.1 + z.2) + tame z.2 * tame (z.1 + z.2)

theorem bulk_int : Integrable bulk := by
  have h : Integrable (fun z : Vec4 × Vec4 => tame z.1 * tame z.2) := tame_int.mul_prod tame_int
  refine (h.add ?_).add ?_
  · exact (measurePreserving_prod_add (volume : Measure Vec4)
      (volume : Measure Vec4)).integrable_comp_of_integrable h
  · exact (measurePreserving_prod_add_swap_right (volume : Measure Vec4)
      (volume : Measure Vec4)).integrable_comp_of_integrable h
end
end QED.ChainPilot.Twin.Space.Tame
end
