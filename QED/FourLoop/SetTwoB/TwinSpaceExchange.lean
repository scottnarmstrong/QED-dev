/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceExchangeBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exchange of the parameter integrals and the momentum integrals

A small positive number is added to every electron line. The double integral then converges
absolutely and the order of integration can be exchanged. The number is removed on both sides by
dominated convergence.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space.Swap
noncomputable section
open Tame
variable {a b x y δ : ℝ} {n : ℕ} {T : Term} {l : List (Fin 5)} {k : Vec4} {z : Vec4 × Vec4}
  {ι : (Fin n → ℝ) → Fin 5 → ℝ}

/-! ### Bounds at a positive shift -/

theorem mono_size (l : List (Fin 5)) (z : Vec4 × Vec4) : ‖mono l (letters z)‖ ≤
    2 ^ l.length * 2 ^ (l.count 3 + l.count 4) *
      (size z.1 ^ (first l + l.count 3) * size z.2 ^ (second l + l.count 4)) := by
  have h (k : Vec4) : ‖k‖ ≤ size k ∧ 2 * |k 0| ≤ 2 * size k := by
    have := coord_norm k 0
    unfold size
    constructor <;> linarith
  have p₁ := size_pos z.1
  have p₂ := size_pos z.2
  refine (mono_le l z).trans ?_
  calc _ ≤ 2 ^ l.length * ((size z.1 ^ first l * (2 * size z.1) ^ l.count 3) *
        (size z.2 ^ second l * (2 * size z.2) ^ l.count 4)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h z.1).1 _)
            (pow_le_pow_left₀ (by positivity) (h z.1).2 _) (by positivity) (by positivity))
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h z.2).1 _)
            (pow_le_pow_left₀ (by positivity) (h z.2).2 _) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by
        rw [mul_pow, mul_pow, pow_add 2, pow_add (size z.1), pow_add (size z.2)]
        ring

/-- The decay at large momenta is sufficient. -/
theorem ultraviolet (hd : Decays T l) (z : Vec4 × Vec4) :
    size z.1 ^ (first l + l.count 3) * size z.2 ^ (second l + l.count 4) *
      ((size z.1 ^ (2 * T.i + 4))⁻¹ * (size z.2 ^ (2 * T.j + 4))⁻¹ *
        (size (z.1 + z.2) ^ (2 * T.k))⁻¹) ≤ bulk z := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, -⟩ := hd
  have p₁ := size_pos z.1
  have p₂ := size_pos z.2
  have p₃ := size_pos (z.1 + z.2)
  have e₁ : size z.1 ^ (2 * T.i + 4) =
      size z.1 ^ decay₁ T l * size z.1 ^ (first l + l.count 3) := by
    rw [← pow_add, decay₁, Nat.sub_add_cancel d₁]
  have e₂ : size z.2 ^ (2 * T.j + 4) =
      size z.2 ^ decay₂ T l * size z.2 ^ (second l + l.count 4) := by
    rw [← pow_add, decay₂, Nat.sub_add_cancel d₂]
  have h := spread (size_one z.1) (size_one z.2) (size_one (z.1 + z.2)) d₃ d₄ d₅ d₆
  have i₁ := (size_inv z.1).1
  have i₂ := (size_inv z.2).1
  have i₃ := (size_inv (z.1 + z.2)).1
  have t (k : Vec4) : (size k ^ 5)⁻¹ ≤ tame k := le_add_of_nonneg_right (spike_nn k)
  calc _ = (size z.1 ^ decay₁ T l * size z.2 ^ decay₂ T l * size (z.1 + z.2) ^ (2 * T.k))⁻¹ := by
        rw [e₁, e₂]
        field_simp
    _ ≤ _ := h
    _ ≤ _ := by
        unfold bulk
        exact add_le_add (add_le_add (mul_le_mul (t _) (t _) i₂ (tame_nn _))
          (mul_le_mul (t _) (t _) i₃ (tame_nn _))) (mul_le_mul (t _) (t _) i₃ (tame_nn _))

theorem shift_re (k : Vec4) (δ : ℝ) : (line k + (δ : ℂ)).re = ‖k‖ ^ 2 + δ := by
  rw [Complex.add_re, line_re, Complex.ofReal_re]

theorem shift_pos (hδ : 0 < δ) (k : Vec4) : 0 < (line k + (δ : ℂ)).re := by
  rw [shift_re]
  positivity

/-- A shifted line is not smaller than the line. -/
theorem shift_le (hδ : 0 ≤ δ) (k : Vec4) : ‖line k‖ ≤ ‖line k + (δ : ℂ)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, shift_re,
    Complex.add_im, Complex.ofReal_im, add_zero, line_re]
  have := sq_nonneg ‖k‖
  nlinarith [mul_nonneg hδ this, mul_nonneg hδ hδ]

theorem shift_inv (hδ : 0 < δ) (k : Vec4) (i : ℕ) :
    ((‖k‖ ^ 2 + δ) ^ i)⁻¹ ≤ (2 * (1 + δ⁻¹)) ^ i * (size k ^ (2 * i))⁻¹ := by
  have hs := sq_nonneg ‖k‖
  have hp := size_pos k
  have h : size k ^ 2 ≤ 2 * (1 + δ⁻¹) * (‖k‖ ^ 2 + δ) := by
    refine (size_sq k).trans ?_
    have e : 2 * (1 + δ⁻¹) * (‖k‖ ^ 2 + δ) = 2 * (‖k‖ ^ 2 + 1) + 2 * (δ + δ⁻¹ * ‖k‖ ^ 2) := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), pow_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.trans_eq (mul_comm _ _)) i

/-- The bound for the integral of the norm over the parameters. -/
theorem shift_bound (hδ : 0 < δ) (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b) (hy : b ≤ y)
    (hd : Decays T l) : ∃ K : ℝ, ∀ z : Vec4 × Vec4, ‖mono l (letters z)‖ *
      (((‖z.1‖ ^ 2 + δ) ^ T.i * (‖z.2‖ ^ 2 + δ) ^ T.j * (‖z.1 + z.2‖ ^ 2 + δ) ^ T.k)⁻¹ *
        (gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2))) ≤ K * bulk z := by
  set κ := 2 * (1 + δ⁻¹)
  have hκ : 0 ≤ κ := by positivity
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx
  have hyb : 0 ≤ y - b := sub_nonneg.mpr hy
  set M : ℝ := 2 ^ l.length * 2 ^ (l.count 3 + l.count 4)
  refine ⟨M * (κ ^ T.i * κ ^ T.j * κ ^ T.k) * (4 * (x - a) * (4 * (y - b))), fun z => ?_⟩
  have g₁ := gap_size ha hx z.1
  have g₂ := gap_size hb hy z.2
  have p₁ := size_pos z.1
  have p₂ := size_pos z.2
  have p₃ := size_pos (z.1 + z.2)
  have h₁ := shift_inv hδ z.1 T.i
  have h₂ := shift_inv hδ z.2 T.j
  have h₃ := shift_inv hδ (z.1 + z.2) T.k
  have hM := mono_size l z
  rw [mul_inv, mul_inv]
  calc _ ≤ M * (size z.1 ^ (first l + l.count 3) * size z.2 ^ (second l + l.count 4)) *
        (κ ^ T.i * (size z.1 ^ (2 * T.i))⁻¹ * (κ ^ T.j * (size z.2 ^ (2 * T.j))⁻¹) *
          (κ ^ T.k * (size (z.1 + z.2) ^ (2 * T.k))⁻¹) *
            (4 * (x - a) * (size z.1 ^ 4)⁻¹ * (4 * (y - b) * (size z.2 ^ 4)⁻¹))) := by
        refine mul_le_mul hM (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ ?_ ?_) h₃ ?_ ?_)
          (mul_le_mul g₁.2 g₂.2 g₂.1 ?_) (mul_nonneg g₁.1 g₂.1) ?_)
          (mul_nonneg ?_ (mul_nonneg g₁.1 g₂.1)) ?_ <;> positivity
    _ = M * (κ ^ T.i * κ ^ T.j * κ ^ T.k) * (4 * (x - a) * (4 * (y - b))) *
        (size z.1 ^ (first l + l.count 3) * size z.2 ^ (second l + l.count 4) *
          ((size z.1 ^ (2 * T.i + 4))⁻¹ * (size z.2 ^ (2 * T.j + 4))⁻¹ *
            (size (z.1 + z.2) ^ (2 * T.k))⁻¹)) := by
        rw [pow_add (size z.1) (2 * T.i) 4, pow_add (size z.2) (2 * T.j) 4, mul_inv, mul_inv]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ultraviolet hd z) (by positivity)

/-! ### The double integral at a positive shift -/

/-- The factor which comes from the shift of the lines. -/
def damp (δ : ℝ) (p : Fin 5 → ℝ) : ℝ := exp (-(δ * (p 0 + p 1 + p 2)))

theorem pull_damp (δ : ℝ) (z : Vec4 × Vec4) (p : Fin 5 → ℝ) :
    pull (line z.1 + δ) (line z.2 + δ) (line (z.1 + z.2) + δ) (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) p =
      (damp δ p : ℂ) * Complex.exp (-phase p (letters z)) := by
  have h₀ : letters z 0 = ((‖z.1‖ ^ 2 : ℝ) : ℂ) := rfl
  have h₁ : letters z 1 = ((‖z.2‖ ^ 2 : ℝ) : ℂ) := rfl
  rw [pull, damp, phase, lineA_eq, lineB_eq, lineC_eq, h₀, h₁, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The integrand in the parameters and the momenta. -/
def whole (T : Term) (l : List (Fin 5)) (a x b y δ : ℝ) (p : Fin 5 → ℝ) (z : Vec4 × Vec4) : ℂ :=
  mono l (letters z) * kernel T a x b y (line z.1 + δ) (line z.2 + δ) (line (z.1 + z.2) + δ)
    (‖z.1‖ ^ 2) (‖z.2‖ ^ 2) p

theorem slot_cont (n : ℕ) : Continuous (slot n) := by
  unfold slot
  split_ifs <;> fun_prop

theorem load_cont (T : Term) : Continuous (load T) :=
  (((slot_cont _).comp (continuous_apply 0)).mul ((slot_cont _).comp (continuous_apply 1))).mul
    ((slot_cont _).comp (continuous_apply 2))

theorem pairDrop_cont (a x b y : ℝ) : Continuous (pairDrop a x b y) := by
  unfold pairDrop drop
  fun_prop

theorem line_meas : Measurable line := line_cont.measurable

theorem whole_meas (T : Term) (l : List (Fin 5)) (a x b y δ : ℝ) (hι : Measurable ι) :
    Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => whole T l a x b y δ (ι q.1) q.2 := by
  have hp : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => ι q.1 := hι.comp measurable_fst
  have h (i : Fin 5) : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => ((ι q.1 i : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp hp)
  have k₁ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have k₂ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => q.2.2 :=
    measurable_snd.comp measurable_snd
  have s₁ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => ((‖q.2.1‖ ^ 2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (k₁.norm.pow_const 2)
  have s₂ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => ((‖q.2.2‖ ^ 2 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (k₂.norm.pow_const 2)
  have h₁ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => mono l (letters q.2) :=
    (mono_cont l).measurable.comp measurable_snd
  have h₂ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) => ((load T (ι q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((load_cont T).measurable.comp hp)
  have h₃ : Measurable fun q : (Fin n → ℝ) × (Vec4 × Vec4) =>
      ((pairDrop a x b y (ι q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((pairDrop_cont a x b y).measurable.comp hp)
  have h₄ := ((((h 0).mul ((line_meas.comp k₁).add_const (δ : ℂ))).add
    ((h 1).mul ((line_meas.comp (k₁.add k₂)).add_const (δ : ℂ)))).add
      ((h 2).mul ((line_meas.comp k₂).add_const (δ : ℂ)))).add ((h 3).mul s₁) |>.add
        ((h 4).mul s₂)
  exact h₁.mul ((h₂.mul h₃).mul (Complex.measurable_exp.comp h₄.neg))

theorem whole_int (c : Chart n ι T) (hδ : 0 < δ) (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b)
    (hy : b ≤ y) (hd : Decays T l) :
    Integrable (fun q : (Fin n → ℝ) × (Vec4 × Vec4) => whole T l a x b y δ (ι q.1) q.2)
      ((volume.restrict (orthant n)).prod volume) := by
  have hm := whole_meas T l a x b y δ c.meas
  obtain ⟨K, hK⟩ := shift_bound (T := T) (l := l) hδ ha hx hb hy hd
  have hs (k : Vec4) {c : ℝ} (hc : 1 ≤ c) : 0 < ‖k‖ ^ 2 + c := by positivity
  have h₁ (z : Vec4 × Vec4) : Integrable (fun w => whole T l a x b y δ (ι w) z)
      (volume.restrict (orthant n)) :=
    (c.value (A := line z.1 + δ) (B := line z.2 + δ) (C := line (z.1 + z.2) + δ)
      (s := ‖z.1‖ ^ 2) (t := ‖z.2‖ ^ 2) (shift_pos hδ _) (shift_pos hδ _) (shift_pos hδ _)
      (hs _ ha) (hs _ (ha.trans hx)) (hs _ hb) (hs _ (hb.trans hy))).1.const_mul
        (mono l (letters z))
  have h₂ (z : Vec4 × Vec4) :
      ∫ w in orthant n, ‖whole T l a x b y δ (ι w) z‖ ≤ K * bulk z := by
    have e (w : Fin n → ℝ) : ‖whole T l a x b y δ (ι w) z‖ = ‖mono l (letters z)‖ *
        ‖kernel T a x b y (line z.1 + δ) (line z.2 + δ) (line (z.1 + z.2) + δ) (‖z.1‖ ^ 2)
          (‖z.2‖ ^ 2) (ι w)‖ := norm_mul _ _
    simp only [e]
    rw [integral_const_mul, c.norm_value (shift_pos hδ _) (shift_pos hδ _) (shift_pos hδ _) hx hy
      (hs _ ha) (hs _ hb), shift_re, shift_re, shift_re]
    exact hK z
  have h₃ : AEStronglyMeasurable (fun z => ∫ w in orthant n, ‖whole T l a x b y δ (ι w) z‖) :=
    (hm.norm.stronglyMeasurable.comp_measurable
      measurable_swap).integral_prod_right'.aestronglyMeasurable
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨.of_forall h₁, ?_⟩
  refine (bulk_int.const_mul K).mono' h₃ (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact h₂ z

/-- The momentum integrand at a positive shift. -/
def shifted (T : Term) (l : List (Fin 5)) (a x b y δ : ℝ) (z : Vec4 × Vec4) : ℂ :=
  mono l (letters z) * (((line z.1 + δ) ^ T.i * (line z.2 + δ) ^ T.j *
    (line (z.1 + z.2) + δ) ^ T.k)⁻¹ * ((gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2) : ℝ) : ℂ))

/-- The parameter integrand without a shift. -/
def bare (T : Term) (l : List (Fin 5)) (a x b y : ℝ) (p : Fin 5 → ℝ) : ℂ :=
  (load T p : ℂ) * gaussian l p * pairDrop a x b y p

theorem swap_shifted (c : Chart n ι T) (hδ : 0 < δ) (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b)
    (hy : b ≤ y) (hd : Decays T l) :
    ∫ w in orthant n, (damp δ (ι w) : ℂ) * bare T l a x b y (ι w) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ z, shifted T l a x b y δ z := by
  have hs (k : Vec4) {c : ℝ} (hc : 1 ≤ c) : 0 < ‖k‖ ^ 2 + c := by positivity
  have h := integral_integral_swap (f := fun w z => whole T l a x b y δ (ι w) z)
    (whole_int (l := l) c hδ ha hx hb hy hd)
  have h₁ (w : Fin n → ℝ) : (damp δ (ι w) : ℂ) * bare T l a x b y (ι w) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ z, whole T l a x b y δ (ι w) z := by
    have e (z : Vec4 × Vec4) : whole T l a x b y δ (ι w) z =
        (load T (ι w) : ℂ) * pairDrop a x b y (ι w) * damp δ (ι w) *
          (mono l (letters z) * Complex.exp (-phase (ι w) (letters z))) := by
      rw [whole, kernel, pull_damp]
      ring
    simp only [e, integral_const_mul]
    rw [bare, gaussian]
    ring
  have h₂ (z : Vec4 × Vec4) : ∫ w in orthant n, whole T l a x b y δ (ι w) z =
      shifted T l a x b y δ z := by
    simp only [whole, integral_const_mul]
    rw [(c.value (shift_pos hδ _) (shift_pos hδ _) (shift_pos hδ _) (hs _ ha)
      (hs _ (ha.trans hx)) (hs _ hb) (hs _ (hb.trans hy))).2, shifted]
  simp only [h₁, integral_const_mul]
  rw [h]
  simp only [h₂]

/-! ### Removal of the shift -/

theorem damp_range (hδ : 0 ≤ δ) {p : Fin 5 → ℝ} (h₀ : 0 ≤ p 0) (h₁ : 0 ≤ p 1) (h₂ : 0 ≤ p 2) :
    ‖(damp δ p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, damp, Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem damp_tends (p : Fin 5 → ℝ) :
    Tendsto (fun δ => (damp δ p : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun δ => (damp δ p : ℂ) := by unfold damp; fun_prop
  simpa [damp] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem parameter_limit (c : Chart n ι T)
    (hP : IntegrableOn (fun w => bare T l a x b y (ι w)) (orthant n)) :
    Tendsto (fun δ => ∫ w in orthant n, (damp δ (ι w) : ℂ) * bare T l a x b y (ι w)) (𝓝[>] 0)
      (𝓝 (∫ w in orthant n, bare T l a x b y (ι w))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖bare T l a x b y (ι w)‖)
    (.of_forall fun δ => ?_) ?_ hP.norm (.of_forall fun w => ?_)
  · have hc : Continuous fun p : Fin 5 → ℝ => (damp δ p : ℂ) := by unfold damp; fun_prop
    exact (hc.measurable.comp c.meas).aestronglyMeasurable.mul hP.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    filter_upwards [ae_restrict_mem (orthant_meas n)] with w hw
    obtain ⟨h₀, h₁, h₂, -, -⟩ := c.pos w hw
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_range (le_of_lt hδ) h₀ h₁ h₂)
  · simpa using (damp_tends (ι w)).mul_const (bare T l a x b y (ι w))

theorem shifted_meas (T : Term) (l : List (Fin 5)) (a x b y δ : ℝ) :
    Measurable (shifted T l a x b y δ) := by
  have hl := line_cont
  have h : Continuous fun z : Vec4 × Vec4 => (line z.1 + (δ : ℂ)) ^ T.i *
      (line z.2 + (δ : ℂ)) ^ T.j * (line (z.1 + z.2) + (δ : ℂ)) ^ T.k := by fun_prop
  exact (mono_cont l).measurable.mul (h.measurable.inv.mul
    (Complex.measurable_ofReal.comp (gaps_meas a x b y)))

theorem summand_eq (z : Vec4 × Vec4) : summand a x b y T l z =
    mono l (letters z) * ((line z.1 ^ T.i * line z.2 ^ T.j * line (z.1 + z.2) ^ T.k)⁻¹ *
      ((gap a x (‖z.1‖ ^ 2) * gap b y (‖z.2‖ ^ 2) : ℝ) : ℂ)) := by
  rw [summand, Term.den, lineA_eq, lineB_eq, lineC_eq, div_eq_mul_inv, mul_assoc]

theorem momentum_limit (hM : Integrable (summand a x b y T l)) :
    Tendsto (fun δ => ∫ z, shifted T l a x b y δ z) (𝓝[>] 0)
      (𝓝 (∫ z, summand a x b y T l z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖summand a x b y T l z‖)
    (.of_forall fun δ => (shifted_meas T l a x b y δ).aestronglyMeasurable) ?_ hM.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    filter_upwards [generic] with z hz
    have hn {k : Vec4} (hk : k ≠ 0) : 0 < ‖line k‖ := norm_pos_iff.mpr (line_ne hk)
    have n₁ := hn hz.1
    have n₂ := hn hz.2.1
    have n₃ := hn hz.2.2
    have hδ' : 0 ≤ δ := le_of_lt hδ
    rw [summand_eq, shifted, norm_mul, norm_mul, norm_mul (mono l (letters z)), norm_mul (_⁻¹),
      norm_inv, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_)
      (norm_nonneg _)) (norm_nonneg _)
    gcongr <;> exact shift_le hδ' _
  · filter_upwards [generic] with z hz
    rw [summand_eq]
    have h (k : Vec4) (i : ℕ) :
        Tendsto (fun δ : ℝ => (line k + (δ : ℂ)) ^ i) (𝓝[>] 0) (𝓝 (line k ^ i)) := by
      have hc : Continuous fun δ : ℝ => (line k + (δ : ℂ)) ^ i := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hne : line z.1 ^ T.i * line z.2 ^ T.j * line (z.1 + z.2) ^ T.k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (line_ne hz.1)) (pow_ne_zero _ (line_ne hz.2.1)))
        (pow_ne_zero _ (line_ne hz.2.2))
    exact ((((h _ _).mul (h _ _)).mul (h _ _)).inv₀ hne |>.mul_const _).const_mul _

/-- **Exchange of the parameters and the momenta** for one monomial. -/
theorem swap (c : Chart n ι T) (ha : 1 ≤ a) (hx : a ≤ x) (hb : 1 ≤ b) (hy : b ≤ y)
    (hd : Decays T l) (hM : Integrable (summand a x b y T l))
    (hP : IntegrableOn (fun w => bare T l a x b y (ι w)) (orthant n)) :
    ∫ w in orthant n, bare T l a x b y (ι w) =
      ((π ^ 4)⁻¹ : ℝ) * ∫ z, summand a x b y T l z := by
  refine tendsto_nhds_unique (parameter_limit c hP)
    (((momentum_limit hM).const_mul (((π ^ 4)⁻¹ : ℝ) : ℂ)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (swap_shifted c hδ ha hx hb hy hd).symm

theorem four_lines : ∀ T ∈ ladderTerms ++ selfTerms, 1 ≤ T.i ∧ T.j = 0 ∧ 1 ≤ T.k := by
  decide +kernel
theorem five_lines : ∀ T ∈ cornerTerms ++ crossTerms, 1 ≤ T.i ∧ 1 ≤ T.j ∧ 1 ≤ T.k := by
  decide +kernel
end
end Swap

/-- Integration over the parameters produces the propagators. -/
theorem exchange (hp : ParamFinite) : Exchange := by
  intro a x b y ha hx hb hy
  have ha' : 1 ≤ a := by linarith
  have hb' : 1 ≤ b := by linarith
  obtain ⟨h₄, h₅⟩ := hp a x b y ha hx hb hy
  constructor
  · intro T hT r hr
    obtain ⟨hi, hj, hk⟩ := Swap.four_lines T hT
    obtain ⟨hd, hm⟩ := Tame.four_mild T hT r hr
    exact Swap.swap (Swap.chart_four hi hj hk) ha' hx hb' hy hd
      (Tame.summand_int ha' hx hb' hy T hd hm) (h₄ T (List.mem_append_left _ hT) r hr)
  · intro T hT r hr
    obtain ⟨hi, hj, hk⟩ := Swap.five_lines T hT
    obtain ⟨hd, hm⟩ := Tame.five_mild T hT r hr
    exact Swap.swap (Swap.chart_five hi hj hk) ha' hx hb' hy hd
      (Tame.summand_int ha' hx hb' hy T hd hm) (h₅ T hT r hr)
end QED.ChainPilot.Twin.Space
end
