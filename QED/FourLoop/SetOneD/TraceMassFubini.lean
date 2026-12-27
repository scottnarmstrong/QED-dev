/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceMassBare
public import QED.FourLoop.SetOneD.ShiftZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exchange of the integrals for the words without photons

For a word without photons and one product of scalar products of its lines, the sum over the
flavours is absolutely integrable in the loop momentum and the parameters of the electron lines
together: `joint_integrable`. All bounds depend on the parameters only through their sum `s`: the
Gaussian integral grows like a power of `1 / s`, and the sum over the flavours gains one factor `s`
in the terms with the highest power, because the second moment of the flavours vanishes.
-/

@[expose] public section

open MeasureTheory Set QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The sum over the flavours -/

/-- The sum over the flavours of the exponentials of the squared mass times `s`, with a power of
the squared mass. -/
def flavourSum (X : Params) (a : ℕ) (s : ℝ) : ℝ :=
  ∑ f, (flavors X).coeff f * relMass X f ^ (2 * a) * Real.exp (-(relMass X f ^ 2 * s))

variable {X : Params}

theorem flavourSum_le (hX : Regulated X) (a : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → |flavourSum X a s| ≤ C * Real.exp (-s) := by
  refine ⟨∑ f, |(flavors X).coeff f * relMass X f ^ (2 * a)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s hs => ?_⟩
  rw [flavourSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [abs_mul _ (Real.exp _), Real.abs_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  nlinarith [relMass_ge hX f, mul_nonneg (sub_nonneg.mpr (relMass_ge hX f)) hs.le,
    mul_nonneg (sub_nonneg.mpr (relMass_ge hX f)) (mul_nonneg (zero_le_one.trans
      (relMass_ge hX f)) hs.le)]

theorem second_moment (hX : Regulated X) : ∑ f, (flavors X).coeff f * relMass X f ^ 2 = 0 := by
  exact_mod_cast flavour_moment hX

/-- **The gain from the sum over the flavours**: a factor `s` for small `s`. -/
theorem flavourSum_one_le (hX : Regulated X) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → |flavourSum X 1 s| ≤ C * (s * Real.exp (-s)) := by
  refine ⟨∑ f, |(flavors X).coeff f * relMass X f ^ 2| * relMass X f ^ 2,
    Finset.sum_nonneg fun _ _ => by positivity, fun s hs => ?_⟩
  have e : flavourSum X 1 s = ∑ f, (flavors X).coeff f * relMass X f ^ 2 *
      (Real.exp (-(relMass X f ^ 2 * s)) - Real.exp (-s)) := by
    simp only [flavourSum, mul_one, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, second_moment hX, zero_mul, sub_zero]
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hM : 1 ≤ relMass X f ^ 2 := one_le_pow₀ (relMass_ge hX f)
  set c := relMass X f ^ 2
  have h1 : Real.exp (-(c * s)) = Real.exp (-s) * Real.exp (-((c - 1) * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-((c - 1) * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hs.le])
  have h3 := Real.add_one_le_exp (-((c - 1) * s))
  have h0 := Real.exp_pos (-s)
  rw [h1, abs_le]
  constructor <;> nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h2), mul_nonneg h0.le hs.le,
    mul_nonneg h0.le (by linarith : 0 ≤ Real.exp (-((c - 1) * s)) + (c - 1) * s - 1)]

/-- **The common bound in the sum `s` of the parameters** for all products of `p ≤ r` pairs. -/
theorem weight_le (hX : Regulated X) {p r : ℕ} (hp : p ≤ r) : ∃ C, 0 ≤ C ∧ ∀ s, 0 < s →
    |flavourSum X (r + 1 - p) s| * (s⁻¹ ^ 2 * (1 + s⁻¹) ^ p) ≤
      C * ((1 + s⁻¹) ^ (r + 1) * Real.exp (-s)) := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨C, hC, h⟩ := flavourSum_one_le hX
    refine ⟨C, hC, fun s hs => ?_⟩
    have hi : 0 < s⁻¹ := inv_pos.mpr hs
    rw [show p + 1 - p = 1 by omega]
    refine (mul_le_mul_of_nonneg_right (h s hs) (by positivity)).trans ?_
    have e : C * (s * Real.exp (-s)) * (s⁻¹ ^ 2 * (1 + s⁻¹) ^ p) =
        C * (s⁻¹ * (1 + s⁻¹) ^ p * Real.exp (-s)) := by
      field_simp
    rw [e, pow_succ']
    gcongr
    linarith
  · obtain ⟨C, hC, h⟩ := flavourSum_le hX (r + 1 - p)
    refine ⟨C, hC, fun s hs => ?_⟩
    have hi : 0 < s⁻¹ := inv_pos.mpr hs
    refine (mul_le_mul_of_nonneg_right (h s hs) (by positivity)).trans ?_
    have h1 : s⁻¹ ^ 2 * (1 + s⁻¹) ^ p ≤ (1 + s⁻¹) ^ (r + 1) :=
      calc _ ≤ (1 + s⁻¹) ^ 2 * (1 + s⁻¹) ^ p := by gcongr; linarith
        _ = (1 + s⁻¹) ^ (2 + p) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    calc _ = C * (s⁻¹ ^ 2 * (1 + s⁻¹) ^ p * Real.exp (-s)) := by ring
      _ ≤ _ := by gcongr

/-! ### The majorant in the parameters -/

theorem total_pos {r : ℕ} {α : Fin (r + 2) → ℝ} (hα : α ∈ posT (r + 2)) : 0 < total α := by
  have hα' : ∀ i, 0 < α i := hα
  exact Finset.sum_pos (fun i _ => hα' i) ⟨0, Finset.mem_univ _⟩

theorem line_majorant {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    IntegrableOn (fun a : ℝ => (1 + a⁻¹) ^ θ * Real.exp (-(a / 2))) (Ioi 0) := by
  have h (s : ℝ) (hs : -1 < s) : IntegrableOn (fun a : ℝ => a ^ s * Real.exp (-(a / 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun a _ => by simp only [Real.rpow_one]; congr 2; ring) measurableSet_Ioi
  refine ((h 0 (by norm_num)).add (h (-θ) (by linarith))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha' : 0 < a := ha
    have hi : 0 < a⁻¹ := inv_pos.mpr ha'
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (Real.rpow_add_le_add_rpow zero_le_one hi.le h0 h1.le).trans (le_of_eq ?_)
    rw [Real.one_rpow, Real.rpow_zero, Real.inv_rpow ha'.le, Real.rpow_neg ha'.le]

/-- **The majorant is integrable** over the parameters of `r + 2` lines. -/
theorem total_majorant (r : ℕ) : IntegrableOn (fun α : Fin (r + 2) → ℝ =>
    (1 + (total α)⁻¹) ^ (r + 1) * Real.exp (-(total α / 2))) (posT (r + 2)) := by
  set θ : ℝ := ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) with hθ
  have h0 : 0 ≤ θ := by positivity
  have h1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    push_cast
    linarith
  have hi : Integrable (fun α : Fin (r + 2) → ℝ => ∏ i, ((1 + (α i)⁻¹) ^ θ *
      Real.exp (-(α i / 2)))) (volume.restrict (posT (r + 2))) := by
    rw [posT_measure]
    exact Integrable.fintype_prod (f := fun _ a => (1 + a⁻¹) ^ θ * Real.exp (-(a / 2)))
      fun _ => line_majorant h0 h1
  refine hi.mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold total
    fun_prop
  · filter_upwards [ae_restrict_mem (measurableSet_posT _)] with α hα
    have hα' : ∀ i, 0 < α i := hα
    have hs := total_pos hα
    have hp : 0 < 1 + (total α)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Finset.prod_mul_distrib,
      ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have e : (1 + (total α)⁻¹) ^ (r + 1) = ∏ _i : Fin (r + 2), (1 + (total α)⁻¹) ^ θ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast (_ ^ θ),
        ← Real.rpow_mul hp.le, hθ, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
    rw [e]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    refine Real.rpow_le_rpow hp.le ?_ h0
    have h2 : α i ≤ total α :=
      Finset.single_le_sum (f := α) (fun j _ => (hα' j).le) (Finset.mem_univ i)
    have := inv_anti₀ (hα' i) h2
    linarith

/-! ### The Gaussian in the loop momentum -/

variable {m : ℕ} (l : List (Letter 0)) (α : Fin m → ℝ)

/-- The loop momentum measured from the centre of the Gaussian. -/
def centred (hm : m ≤ 6) (κ : ℝ) (x : Vec) : Vec :=
  x + (carried l α hm / total α * κ) • axis

variable {α}

theorem share_bounds (hm : m ≤ 6) (hα : ∀ i, 0 < α i) (hs : 0 < total α) :
    0 ≤ carried l α hm / total α ∧ carried l α hm / total α ≤ 1 := by
  have h (i : Fin m) : 0 ≤ α i * carry l (Fin.castLE (hm.trans (by norm_num)) i) ∧
      α i * carry l (Fin.castLE (hm.trans (by norm_num)) i) ≤ α i := by
    have := (hα i).le
    rcases carry_cases l (Fin.castLE (hm.trans (by norm_num)) i) with h | h <;> rw [h] <;>
      simp [this]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hs.le
  · rw [div_le_one hs]
    exact Finset.sum_le_sum fun i _ => (h i).2

theorem bareMom_centred (hm : m ≤ 6) (κ : ℝ) (x : Vec) {i : Fin 9} (hi : (i : ℕ) < 6)
    (μ : Fin 4) : bareMom l κ x i μ = centred l α hm κ x μ +
      (carry l i - carried l α hm / total α) * (κ * axis μ) := by
  rw [bareMom_apply l κ x hi, centred, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The exponent is at least the one of the centred Gaussian. -/
theorem action_ge (hm : m ≤ 6) (hα : ∀ i, 0 < α i) (hs : 0 < total α) (κ : ℝ) (x : Vec) :
    total α * dotE (centred l α hm κ x) (centred l α hm κ x) ≤ bareAction l α hm κ x := by
  have h : total α * dotE (centred l α hm κ x) (centred l α hm κ x) =
      ∑ μ, total α * centred l α hm κ x μ ^ 2 := by rw [dotE_self, Finset.mul_sum]
  have h' : bareAction l α hm κ x = ∑ μ, ∑ i, α i *
      bareMom l κ x (Fin.castLE (hm.trans (by norm_num)) i) μ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [dotE_self, Finset.mul_sum]
  rw [h, h']
  refine Finset.sum_le_sum fun μ _ => ?_
  have hi (i : Fin m) : (Fin.castLE (hm.trans (by norm_num)) i : Fin 9).val < 6 := i.2.trans_le hm
  simp only [fun i => bareMom_centred l (α := α) hm κ x (hi i) μ]
  set y := centred l α hm κ x μ
  set b := κ * axis μ
  set c : Fin m → ℝ := fun i => carry l (Fin.castLE (hm.trans (by norm_num)) i) with hc
  set σ := carried l α hm / total α with hσ
  have h0 : ∑ i, α i * (c i - σ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change carried l α hm - total α * σ = 0
    rw [hσ, mul_div_cancel₀ _ hs.ne', sub_self]
  have e : ∑ i, α i * (y + (c i - σ) * b) ^ 2 =
      total α * y ^ 2 + 2 * y * b * ∑ i, α i * (c i - σ) + b ^ 2 * ∑ i, α i * (c i - σ) ^ 2 := by
    rw [total, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change _ ≤ ∑ i, α i * (y + (c i - σ) * b) ^ 2
  rw [e, h0, mul_zero, add_zero]
  have : 0 ≤ b ^ 2 * ∑ i, α i * (c i - σ) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (hα i).le (sq_nonneg _))
  linarith

theorem dotE_nonneg (v : Vec) : 0 ≤ dotE v v := (sq_nonneg _).trans (norm_sq_le v)

theorem bareMom_le (hm : m ≤ 6) (hα : ∀ i, 0 < α i) (hs : 0 < total α) (κ : ℝ) (x : Vec)
    {i : Fin 9} (hi : (i : ℕ) < 6) : dotE (bareMom l κ x i) (bareMom l κ x i) ≤
      (2 + 2 * κ ^ 2) * (1 + dotE (centred l α hm κ x) (centred l α hm κ x)) := by
  obtain ⟨h0, h1⟩ := share_bounds l hm hα hs
  have hc : (carry l i - carried l α hm / total α) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    rcases carry_cases l i with h | h <;> rw [h] <;> constructor <;> linarith
  set y := centred l α hm κ x with hy
  have h2 : dotE (bareMom l κ x i) (bareMom l κ x i) ≤ 2 * dotE y y + 2 * κ ^ 2 := by
    rw [dotE_self, dotE_self]
    have ha : ∑ μ, (axis μ) ^ 2 = 1 := by simp [axis, Fin.sum_univ_four]
    calc _ ≤ ∑ μ, (2 * y μ ^ 2 + 2 * κ ^ 2 * axis μ ^ 2) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [bareMom_centred l (α := α) hm κ x hi]
          set d := carry l i - carried l α hm / total α
          have h3 : d ^ 2 * (κ * axis μ) ^ 2 ≤ 1 * (κ * axis μ) ^ 2 :=
            mul_le_mul_of_nonneg_right hc (sq_nonneg _)
          nlinarith [sq_nonneg (y μ - d * (κ * axis μ))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, mul_one]
  nlinarith [dotE_nonneg y, mul_nonneg (sq_nonneg κ) (dotE_nonneg y)]

theorem dotE_abs (v w : Vec) : |dotE v w| ≤ (dotE v v + dotE w w) / 2 := by
  have h1 : dotE v v + dotE w w - 2 * dotE v w = ∑ μ, (v μ - w μ) ^ 2 := by
    simp only [dotE, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have h2 : dotE v v + dotE w w + 2 * dotE v w = ∑ μ, (v μ + w μ) ^ 2 := by
    simp only [dotE, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  have h3 : 0 ≤ ∑ μ, (v μ - w μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ μ, (v μ + w μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem pairs_bare_le (hm : m ≤ 6) (hα : ∀ i, 0 < α i) (hs : 0 < total α) (κ : ℝ) (x : Vec)
    {P : List (Fin 9 × Fin 9)} (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    |pairProduct (bareMom l κ x) P| ≤ ((2 + 2 * κ ^ 2) *
      (1 + dotE (centred l α hm κ x) (centred l α hm κ x))) ^ P.length := by
  have hy := dotE_nonneg (centred l α hm κ x)
  induction P with
  | nil => simp [pairProduct]
  | cons p P ih =>
    have h1 := ih fun q hq => hP q (List.mem_cons_of_mem _ hq)
    obtain ⟨a, b⟩ := hP p List.mem_cons_self
    have h2 := (dotE_abs (bareMom l κ x p.1) (bareMom l κ x p.2)).trans
      (by linarith [bareMom_le l hm hα hs κ x a, bareMom_le l hm hα hs κ x b] :
        _ ≤ (2 + 2 * κ ^ 2) * (1 + dotE (centred l α hm κ x) (centred l α hm κ x)))
    rw [List.length_cons, pow_succ']
    change |(List.map _ (p :: P)).prod| ≤ _
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

theorem growth_le {p : ℕ} (hp : p ≤ 2) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    (1 + u) ^ p * Real.exp (-(s * u)) ≤ (4 * (1 + s⁻¹)) ^ p * Real.exp (-(s / 2 * u)) := by
  have hi : 0 < s⁻¹ := inv_pos.mpr hs
  have h1 : 1 + u ≤ (1 + s⁻¹) * (1 + s * u) := by
    have : s⁻¹ * (s * u) = u := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    nlinarith [mul_nonneg hs.le hu]
  have h2 : 1 + s * u ≤ 4 * Real.exp (s * u / 4) := by
    linarith [Real.add_one_le_exp (s * u / 4), mul_nonneg hs.le hu]
  have h3 : 1 + u ≤ 4 * (1 + s⁻¹) * Real.exp (s * u / 4) :=
    h1.trans (by nlinarith)
  have h4 : Real.exp (s * u / 4) ^ p ≤ Real.exp (s * u / 2) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have : (p : ℝ) ≤ 2 := by exact_mod_cast hp
    nlinarith [mul_nonneg hs.le hu]
  calc _ ≤ (4 * (1 + s⁻¹) * Real.exp (s * u / 4)) ^ p * Real.exp (-(s * u)) := by gcongr
    _ ≤ (4 * (1 + s⁻¹)) ^ p * Real.exp (s * u / 2) * Real.exp (-(s * u)) := by
        rw [mul_pow]
        gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **The Gaussian bound** for a product of at most two scalar products. -/
theorem bare_le (hm : m ≤ 6) (hα : ∀ i, 0 < α i) (hs : 0 < total α) (κ : ℝ) (x : Vec)
    {P : List (Fin 9 × Fin 9)} (h2 : P.length ≤ 2)
    (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    |pairProduct (bareMom l κ x) P * Real.exp (-bareAction l α hm κ x)| ≤
      ((2 + 2 * κ ^ 2) * 4) ^ P.length * (1 + (total α)⁻¹) ^ P.length *
        Real.exp (-(total α / 2 * dotE (centred l α hm κ x) (centred l α hm κ x))) := by
  rw [abs_mul, Real.abs_exp]
  have h1 := pairs_bare_le l hm hα hs κ x hP
  have h3 : Real.exp (-bareAction l α hm κ x) ≤
      Real.exp (-(total α * dotE (centred l α hm κ x) (centred l α hm κ x))) :=
    Real.exp_le_exp.mpr (neg_le_neg (action_ge l hm hα hs κ x))
  have h4 := growth_le h2 hs (dotE_nonneg (centred l α hm κ x))
  calc _ ≤ _ := mul_le_mul h1 h3 (Real.exp_pos _).le (by
          have := dotE_nonneg (centred l α hm κ x)
          positivity)
    _ ≤ (2 + 2 * κ ^ 2) ^ P.length * ((4 * (1 + (total α)⁻¹)) ^ P.length *
        Real.exp (-(total α / 2 * dotE (centred l α hm κ x) (centred l α hm κ x)))) := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem centred_gauss (hm : m ≤ 6) (hs : 0 < total α) (κ : ℝ) :
    Integrable (fun x => Real.exp
      (-(total α / 2 * dotE (centred l α hm κ x) (centred l α hm κ x)))) ∧
    ∫ x, Real.exp (-(total α / 2 * dotE (centred l α hm κ x) (centred l α hm κ x))) =
      (2 * Real.pi) ^ 2 * (total α)⁻¹ ^ 2 := by
  obtain ⟨h1, h2⟩ := gauss_vec (half_pos hs)
  have : (volume : Measure Vec).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  refine ⟨h1.comp_add_right _, ?_⟩
  refine (integral_add_right_eq_self (μ := (volume : Measure Vec))
    (fun v : Vec => Real.exp (-(total α / 2 * dotE v v))) _).trans (h2.trans ?_)
  field_simp

/-! ### Both integrals together -/

variable {r : ℕ} {P : List (Fin 9 × Fin 9)}

/-- The integrand in the parameters and the loop momentum, after the sum over the flavours. -/
def joint (X : Params) (l : List (Letter 0)) (κ : ℝ) (P : List (Fin 9 × Fin 9)) {r : ℕ}
    (hr : r + 2 ≤ 6) (α : Fin (r + 2) → ℝ) (x : Vec) : ℝ :=
  flavourSum X (r + 1 - P.length) (total α) *
    (pairProduct (bareMom l κ x) P * Real.exp (-bareAction l α hr κ x))

theorem bareMom_cont (κ : ℝ) (i : Fin 9) : Continuous fun x => bareMom l κ x i := by
  unfold bareMom massMom lineMom
  refine continuous_pi fun μ => ?_
  refine (continuous_finsetSum _ fun a _ => continuous_const.mul ?_).add continuous_const
  refine Fin.cases ?_ (fun j => ?_) a
  · exact continuous_apply μ
  · simp only [placed, Fin.cons_succ]
    exact continuous_const

theorem joint_cont (κ : ℝ) (hr : r + 2 ≤ 6) :
    Continuous (Function.uncurry (joint X l κ P hr)) := by
  have h (i : Fin 9) : Continuous fun z : (Fin (r + 2) → ℝ) × Vec =>
      dotE (bareMom l κ z.2 i) (bareMom l κ z.2 i) := by
    have := (bareMom_cont l κ i).comp (continuous_snd (X := Fin (r + 2) → ℝ))
    unfold dotE
    fun_prop
  have h1 : Continuous fun x => pairProduct (bareMom l κ x) P := by
    unfold pairProduct
    refine continuous_list_prod _ fun p _ => ?_
    have h1 := bareMom_cont l κ p.1
    have h2 := bareMom_cont l κ p.2
    unfold dotE
    fun_prop
  have h2 : Continuous fun z : (Fin (r + 2) → ℝ) × Vec => bareAction l z.1 hr κ z.2 := by
    unfold bareAction
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul (h _)
  have h3 : Continuous fun z : (Fin (r + 2) → ℝ) × Vec =>
      flavourSum X (r + 1 - P.length) (total z.1) := by
    unfold flavourSum total
    fun_prop
  exact h3.mul ((h1.comp continuous_snd).mul (Real.continuous_exp.comp h2.neg))

theorem joint_le (hr : r + 2 ≤ 6) {α : Fin (r + 2) → ℝ} (hα : ∀ i, 0 < α i) (hs : 0 < total α)
    (κ : ℝ) (h2 : P.length ≤ 2) (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) (x : Vec) :
    ‖joint X l κ P hr α x‖ ≤ |flavourSum X (r + 1 - P.length) (total α)| *
      (((2 + 2 * κ ^ 2) * 4) ^ P.length * (1 + (total α)⁻¹) ^ P.length) *
        Real.exp (-(total α / 2 * dotE (centred l α hr κ x) (centred l α hr κ x))) := by
  have h := mul_le_mul_of_nonneg_left (bare_le l hr hα hs κ x h2 hP)
    (abs_nonneg (flavourSum X (r + 1 - P.length) (total α)))
  rw [← abs_mul, ← mul_assoc (|_|)] at h
  exact h

theorem norm_integral_le {F g : Vec → ℝ} (hF : Continuous F) (hg : Integrable g) {A : ℝ}
    (h : ∀ x, ‖F x‖ ≤ A * g x) : Integrable F ∧ ∫ x, ‖F x‖ ≤ A * ∫ x, g x := by
  have h1 : Integrable F := (hg.const_mul A).mono' hF.aestronglyMeasurable (ae_of_all _ h)
  refine ⟨h1, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono h1.norm (hg.const_mul A) h

/-- The Gaussian integral of the modulus, with a bound in the sum of the parameters. -/
theorem joint_norm (hr : r + 2 ≤ 6) {α : Fin (r + 2) → ℝ} (hα : ∀ i, 0 < α i) (hs : 0 < total α)
    (κ : ℝ) (h2 : P.length ≤ 2) (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    Integrable (joint X l κ P hr α) ∧ ∫ x, ‖joint X l κ P hr α x‖ ≤
      ((2 + 2 * κ ^ 2) * 4) ^ P.length * (2 * Real.pi) ^ 2 *
        (|flavourSum X (r + 1 - P.length) (total α)| *
          ((total α)⁻¹ ^ 2 * (1 + (total α)⁻¹) ^ P.length)) := by
  obtain ⟨g1, g2⟩ := centred_gauss l hr hs κ
  have hc : Continuous (joint X l κ P hr α) :=
    Continuous.uncurry_left (f := joint X l κ P hr) α (joint_cont l κ hr)
  obtain ⟨i1, i2⟩ := norm_integral_le hc g1 (joint_le (X := X) l hr hα hs κ h2 hP)
  refine ⟨i1, i2.trans (le_of_eq ?_)⟩
  rw [g2]
  ring

/-- **Absolute convergence in the parameters and the loop momentum together.** -/
theorem joint_integrable (hX : Regulated X) (κ : ℝ) (hr : r + 2 ≤ 6) (h2 : P.length ≤ 2)
    (hp : P.length ≤ r) (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    Integrable (Function.uncurry (joint X l κ P hr))
      ((volume.restrict (posT (r + 2))).prod volume) := by
  obtain ⟨C, hC, hw⟩ := weight_le hX hp
  have hm := (joint_cont (X := X) (P := P) l κ hr).aestronglyMeasurable
    (μ := (volume.restrict (posT (r + 2))).prod volume)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_posT _)] with α hα
    exact (joint_norm l hr hα (total_pos hα) κ h2 hP).1
  · refine ((total_majorant r).const_mul (((2 + 2 * κ ^ 2) * 4) ^ P.length *
      (2 * Real.pi) ^ 2 * C)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem (measurableSet_posT _)] with α hα
    have hs := total_pos hα
    have hi : 0 < (total α)⁻¹ := inv_pos.mpr hs
    have h5 : Real.exp (-total α) ≤ Real.exp (-(total α / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (joint_norm (X := X) l hr hα hs κ h2 hP).2.trans ?_
    rw [mul_assoc _ C]
    refine mul_le_mul_of_nonneg_left ((hw _ hs).trans ?_) (by positivity)
    gcongr

/-- The denominators of the electron lines after the sum over the flavours. -/
def flavourLines (X : Params) (l : List (Letter 0)) (κ : ℝ) (a : ℕ) {r : ℕ} (hr : r + 2 ≤ 6)
    (x : Vec) : ℝ :=
  ∑ f, (flavors X).coeff f * relMass X f ^ (2 * a) * ∏ i : Fin (r + 2),
    (dotE (bareMom l κ x (Fin.castLE (hr.trans (by norm_num)) i))
      (bareMom l κ x (Fin.castLE (hr.trans (by norm_num)) i)) + relMass X f ^ 2)⁻¹

theorem joint_parameters (hX : Regulated X) (κ : ℝ) (hr : r + 2 ≤ 6) (x : Vec) :
    ∫ α in posT (r + 2), joint X l κ P hr α x =
      pairProduct (bareMom l κ x) P * flavourLines X l κ (r + 1 - P.length) hr x := by
  set D : Fin (r + 2) → ℝ := fun i => dotE (bareMom l κ x (Fin.castLE (hr.trans (by norm_num)) i))
    (bareMom l κ x (Fin.castLE (hr.trans (by norm_num)) i)) with hD
  have hD0 (f : Fields) (i) : 0 < D i + relMass X f ^ 2 :=
    add_pos_of_nonneg_of_pos (dotE_nonneg _)
      (pow_pos (lt_of_lt_of_le one_pos (relMass_ge hX f)) 2)
  have e : (fun α : Fin (r + 2) → ℝ => joint X l κ P hr α x) = fun α =>
      pairProduct (bareMom l κ x) P * ∑ f, (flavors X).coeff f *
        relMass X f ^ (2 * (r + 1 - P.length)) *
          ∏ i, Real.exp (-(α i * (D i + relMass X f ^ 2))) := by
    funext α
    rw [joint, flavourSum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h : ∏ i, Real.exp (-(α i * (D i + relMass X f ^ 2))) =
        Real.exp (-(relMass X f ^ 2 * total α)) * Real.exp (-bareAction l α hr κ x) := by
      rw [← Real.exp_sum, ← Real.exp_add, bareAction, total, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp only [hD]; ring
    rw [h]
    ring
  have hi (f : Fields) : Integrable (fun α : Fin (r + 2) → ℝ =>
      ∏ i, Real.exp (-(α i * (D i + relMass X f ^ 2)))) (volume.restrict (posT (r + 2))) := by
    rw [posT_measure]
    exact Integrable.fintype_prod (f := fun i a => Real.exp (-(a * (D i + relMass X f ^ 2))))
      fun i => (exp_line (hD0 f i)).1
  rw [e, integral_const_mul, integral_finsetSum _ fun f _ => (hi f).const_mul _]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [integral_const_mul, posT_measure,
    integral_fintype_prod_eq_prod fun i a => Real.exp (-(a * (D i + relMass X f ^ 2)))]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (exp_line (hD0 f i)).2)

/-- **One product of scalar products**: the integral over the loop momentum as an integral over the
parameters, both absolutely convergent after the sum over the flavours. -/
theorem bare_product (hX : Regulated X) (κ : ℝ) (hr : r + 2 ≤ 6) (h2 : P.length ≤ 2)
    (hp : P.length ≤ r) (hP : ∀ p ∈ P, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6) :
    let F := fun x =>
      pairProduct (bareMom l κ x) P * flavourLines X l κ (r + 1 - P.length) hr x
    let G := fun α : Fin (r + 2) → ℝ => flavourSum X (r + 1 - P.length) (total α) *
      ((total α)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * massRate l ![] α)) *
        pairMean (cov (massRow l) (massParam ![] α))
          (mean (massRow l) (massExt l) (massParam ![] α)) (κ ^ 2) P)
    Integrable F ∧ IntegrableOn G (posT (r + 2)) ∧
      ∫ x, F x = Real.pi ^ 2 * ∫ α in posT (r + 2), G α := by
  intro F G
  have h := joint_integrable l hX κ hr h2 hp hP
  have hF : F = fun x => ∫ α in posT (r + 2), joint X l κ P hr α x :=
    funext fun x => (joint_parameters l hX κ hr x).symm
  have hG {α : Fin (r + 2) → ℝ} (hα : α ∈ posT (r + 2)) :
      ∫ x, joint X l κ P hr α x = Real.pi ^ 2 * G α := by
    simp only [joint]
    rw [integral_const_mul, bare_gauss l α hr (total_pos hα) κ (h2.trans (by norm_num)) hP]
    simp only [G]
    ring
  have h1 : IntegrableOn (fun α => Real.pi ^ 2 * G α) (posT (r + 2)) :=
    IntegrableOn.congr_fun h.integral_prod_left (fun α hα => hG hα) (measurableSet_posT _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]
    exact h.integral_prod_right
  · refine (h1.const_mul (Real.pi ^ 2)⁻¹).congr (ae_of_all _ fun α => ?_)
    simp only
    rw [inv_mul_cancel_left₀ (by positivity)]
  · rw [hF, ← integral_integral_swap h, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_posT _) fun α hα => hG hα

end

end QED.FourLoop.QuenchedLoop.Electron
end
