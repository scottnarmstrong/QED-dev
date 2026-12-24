/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEEngine
import QED.ThreeLoopE.SetEOneFix
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-loop blocks of the letter engine

One photon with the fixed parameter `b > 0` and `n` electron lines with the parameters `x`. Put
`V = b + ∑ x i`.

* `massBlock`: the weight `V ^ (-d/2) * exp (-(∑ x i) ^ 2 / V)` of an electron line on the mass
  shell. The atoms are `d / 2`, `b`, `1 / V`, and the parameters `x i`. This is the block of the
  massive vertex (`n = 2`), of the massive self-energy and of a soft photon (`n = 1`).
* `sharpBlock`: the weight `V ^ (-d/2)`, for `n < d / 2`. The atoms are `d / 2`, `b`, `1 / V`, and
  the bounded functions `x i / V`. This is the block of an ultraviolet one-loop subgraph.

In both tables the atom `i + 3` belongs to the line `i`, and the atoms `0`, `1` are constants.
-/

@[expose] public section

open MeasureTheory Set Real QED.DimReg.DilVal

namespace QED.ThreeLoopE.OneBlock

open Engine

/-! ### Tables -/

/-- The monomial of the atom `i`. -/
def var (i : ℕ) : Mono := List.replicate i 0 ++ [1]

/-- The atoms `1/V` and `x i` of a massive block, and the relation `b / V + ∑ x i / V = 1`. -/
def massTab (n : ℕ) : Table where
  n := n
  datom k
    | 0 => []
    | 1 => []
    | 2 => [(madd (var (k + 3)) [0, 0, 2], -1)]
    | j + 3 => if j = k then [(var (k + 3), 1)] else []
  dlog k := (madd (var (k + 3)) [1, 0, 1], -1) ::
    ((List.range n).map (fun i => (madd (var (k + 3)) (madd (var (i + 3)) [0, 0, 1]), -2)) ++
      (List.range n).flatMap fun i => (List.range n).map fun j =>
        (madd (var (k + 3)) (madd (var (i + 3)) (madd (var (j + 3)) [0, 0, 2])), 1))
  rels := [([0, 1, 1], 1) :: ([], -1) ::
    (List.range n).map fun i => (madd (var (i + 3)) [0, 0, 1], 1)]
  consts := [0, 1]

/-- The atoms `1/V` and `x i / V` of a sharp block, and the relation `b / V + ∑ x i / V = 1`. -/
def sharpTab (n : ℕ) : Table where
  n := n
  datom k
    | 0 => []
    | 1 => []
    | 2 => [(madd (var (k + 3)) [0, 0, 1], -1)]
    | j + 3 => (madd (var (k + 3)) (var (j + 3)), -1) :: if j = k then [(var (k + 3), 1)] else []
  dlog k := [(madd (var (k + 3)) [1], -1)]
  rels := [([0, 1, 1], 1) :: ([], -1) :: (List.range n).map fun i => (var (i + 3), 1)]
  consts := [0, 1]

/-! ### Evaluation -/

theorem eval_nil (v : ℕ → ℝ) : CPoly.eval [] v = 0 := rfl

theorem eval_cons (t : Mono × ℤ) (P : CPoly) (v : ℕ → ℝ) :
    CPoly.eval (t :: P) v = t.2 * t.1.eval v + CPoly.eval P v := by simp [CPoly.eval]

theorem eval_append (P Q : CPoly) (v : ℕ → ℝ) :
    CPoly.eval (P ++ Q) v = CPoly.eval P v + CPoly.eval Q v := by simp [CPoly.eval]

theorem eval_map_range (n : ℕ) (f : ℕ → Mono × ℤ) (v : ℕ → ℝ) :
    CPoly.eval ((List.range n).map f) v = ∑ i ∈ Finset.range n, ((f i).2 : ℝ) * (f i).1.eval v := by
  induction n with
  | zero => simp [CPoly.eval]
  | succ n ih => simp [List.range_succ, eval_append, ih, Finset.sum_range_succ, eval_cons, eval_nil]

theorem eval_flatMap_range (n : ℕ) (f : ℕ → CPoly) (v : ℕ → ℝ) :
    CPoly.eval ((List.range n).flatMap f) v = ∑ i ∈ Finset.range n, (f i).eval v := by
  induction n with
  | zero => simp [CPoly.eval]
  | succ n ih => simp [List.range_succ, eval_append, ih, Finset.sum_range_succ]

theorem eval_madd (p q : Mono) (v : ℕ → ℝ) : (madd p q).eval v = p.eval v * q.eval v := by
  induction p generalizing q v with
  | nil => simp [madd, Mono.eval]
  | cons a p ih =>
    cases q with
    | nil => simp [madd, Mono.eval]
    | cons b q =>
      simp only [madd, Mono.eval, ih, Nat.add_eq, pow_add]
      ring

theorem eval_var (i : ℕ) (v : ℕ → ℝ) : (var i).eval v = v i := by
  induction i generalizing v with
  | zero => simp [var, Mono.eval]
  | succ i ih =>
    have : var (i + 1) = 0 :: var i := by simp [var, List.replicate_succ]
    rw [this, Mono.eval, ih]
    simp

/-- A property of functions that is stable under sums and products passes from the atoms to every
polynomial in the atoms. -/
theorem eval_induction {X : Type*} (p : (X → ℝ) → Prop) (hc : ∀ c : ℝ, p fun _ => c)
    (ha : ∀ f g, p f → p g → p fun x => f x + g x) (hm : ∀ f g, p f → p g → p fun x => f x * g x)
    {v : X → ℕ → ℝ} (hv : ∀ i, p fun x => v x i) (P : CPoly) : p fun x => P.eval (v x) := by
  have hpow (f : X → ℝ) (hf : p f) (e : ℕ) : p fun x => f x ^ e := by
    induction e with
    | zero => simpa using hc 1
    | succ e ih => simpa only [pow_succ] using hm _ _ ih hf
  have hmono (m : Mono) (v : X → ℕ → ℝ) (hv : ∀ i, p fun x => v x i) :
      p fun x => m.eval (v x) := by
    induction m generalizing v with
    | nil => exact hc 1
    | cons e m ih => exact hm _ _ (hpow _ (hv 0) e) (ih (fun x i => v x (i + 1)) fun i => hv _)
  induction P with
  | nil => exact hc 0
  | cons t P ih =>
    simp only [eval_cons]
    exact ha _ _ (hm _ _ (hc _) (hmono _ _ hv)) ih

/-! ### The functions -/

variable {n : ℕ} {d b : ℝ}

/-- The parameter of the line `j`, zero for `j ≥ n`. -/
noncomputable def line (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j, h⟩ else 0

/-- The denominator `V`: the photon parameter plus all electron parameters. -/
noncomputable def vol (b : ℝ) (x : Fin n → ℝ) : ℝ := b + ∑ i, x i

/-- The weight of a massive one-loop block. -/
noncomputable def massW (d b : ℝ) (x : Fin n → ℝ) : ℝ :=
  vol b x ^ (-(d / 2)) * exp (-((∑ i, x i) ^ 2 / vol b x))

/-- The atoms of a massive one-loop block. -/
noncomputable def massAt (d b : ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, _ => d / 2
  | 1, _ => b
  | 2, x => (vol b x)⁻¹
  | j + 3, x => line x j

/-- The atoms of a sharp one-loop block. -/
noncomputable def sharpAt (d b : ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, _ => d / 2
  | 1, _ => b
  | 2, x => (vol b x)⁻¹
  | j + 3, x => line x j / vol b x

theorem sum_line (x : Fin n → ℝ) : ∑ i ∈ Finset.range n, line x i = ∑ i, x i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [line]

theorem line_fin (x : Fin n → ℝ) (k : Fin n) : line x k = x k := by simp [line]

theorem vol_pos (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) : 0 < vol b x :=
  add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => (mem_orth.1 hx i).le)

theorem hasDerivAt_sum (x : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => ∑ i, Function.update x k t i) 1 (x k) := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_pi.1 (hasDerivAt_update x k (x k)) i
  simpa using h

theorem hasDerivAt_vol (x : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => vol b (Function.update x k t)) 1 (x k) :=
  (hasDerivAt_sum x k).const_add b

theorem hasDerivAt_line (x : Fin n → ℝ) (k : Fin n) (j : ℕ) :
    HasDerivAt (fun t => line (Function.update x k t) j) (if j = k then 1 else 0) (x k) := by
  by_cases h : j < n
  · have h1 := hasDerivAt_pi.1 (hasDerivAt_update x k (x k)) ⟨j, h⟩
    simp only [line, h, dite_true]
    refine h1.congr_deriv ?_
    simp [Pi.single_apply, Fin.ext_iff]
  · have : j ≠ k := fun e => h (e ▸ k.2)
    simpa [line, h, this] using hasDerivAt_const (x k) (0 : ℝ)

theorem hasDerivAt_inv {x : Fin n → ℝ} (h : 0 < vol b x) (k : Fin n) :
    HasDerivAt (fun t => (vol b (Function.update x k t))⁻¹) (-(vol b x)⁻¹ ^ 2) (x k) := by
  refine ((hasDerivAt_vol x k).fun_inv (by simpa using h.ne')).congr_deriv ?_
  simp [div_eq_mul_inv]

theorem continuous_line (j : ℕ) : Continuous fun x : Fin n → ℝ => line x j := by
  unfold line
  split_ifs <;> fun_prop

theorem continuous_vol : Continuous fun x : Fin n → ℝ => vol b x := by unfold vol; fun_prop

theorem continuousOn_vol_rpow (hb : 0 < b) (r : ℝ) :
    ContinuousOn (fun x => vol b x ^ r) (orth (Fin n)) :=
  continuous_vol.continuousOn.rpow_const fun _ hx => .inl (vol_pos hb hx).ne'

theorem continuousOn_vol_inv (hb : 0 < b) :
    ContinuousOn (fun x => (vol b x)⁻¹) (orth (Fin n)) :=
  continuous_vol.continuousOn.inv₀ fun _ hx => (vol_pos hb hx).ne'

theorem line_nonneg {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (j : ℕ) : 0 ≤ line x j := by
  unfold line
  split_ifs
  exacts [(mem_orth.1 hx _).le, le_rfl]

theorem line_le {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (j : ℕ) : line x j ≤ ∑ i, x i := by
  have h := fun i => (mem_orth.1 hx i).le
  unfold line
  split_ifs with hj
  exacts [Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ (⟨j, hj⟩ : Fin n)),
    Finset.sum_nonneg fun i _ => h i]

theorem integrableOn_prod {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, f (x i)) (orth (Fin n)) := by
  rw [IntegrableOn, orth, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun _ => hf

/-! ### Convergence -/

/-- **Convergence of a massive one-loop block**: every polynomial in the atoms is integrable. The
exponential dominates all powers of the parameters. -/
theorem integrableOn_mass (hd : 0 ≤ d) (hb : 0 < b) (P : CPoly) :
    IntegrableOn (fun x : Fin n → ℝ => (P.eval fun j => massAt d b j x) * massW d b x)
      (orth (Fin n)) := by
  have hS {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) : 0 ≤ ∑ i, x i :=
    Finset.sum_nonneg fun i _ => (mem_orth.1 hx i).le
  obtain ⟨hc, C, N, hC⟩ := eval_induction
    (fun f : (Fin n → ℝ) → ℝ => ContinuousOn f (orth (Fin n)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin n), |f x| ≤ C * (1 + ∑ i, x i) ^ N)
    (fun c => ⟨continuousOn_const, |c|, 0, fun x _ => by simp⟩)
    (fun f g ⟨hf, C, N, h⟩ ⟨hg, D, M, k⟩ => ⟨hf.add hg, |C| + |D|, N + M, fun x hx => by
      have h1 : 1 ≤ 1 + ∑ i, x i := by linarith [hS hx]
      calc |f x + g x| ≤ C * (1 + ∑ i, x i) ^ N + D * (1 + ∑ i, x i) ^ M :=
            (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))
        _ ≤ |C| * (1 + ∑ i, x i) ^ (N + M) + |D| * (1 + ∑ i, x i) ^ (N + M) := by
            gcongr
            all_goals first | exact le_abs_self _ | omega
        _ = _ := by ring⟩)
    (fun f g ⟨hf, C, N, h⟩ ⟨hg, D, M, k⟩ => ⟨hf.mul hg, C * D, N + M, fun x hx => by
      rw [abs_mul]
      refine (mul_le_mul (h x hx) (k x hx) (abs_nonneg _)
        ((abs_nonneg _).trans (h x hx))).trans_eq (by ring)⟩)
    (v := fun x j => massAt d b j x) (fun i => by
    rcases i with _ | _ | _ | j
    · exact ⟨continuousOn_const, |d / 2|, 0, fun x _ => by simp [massAt]⟩
    · exact ⟨continuousOn_const, |b|, 0, fun x _ => by simp [massAt]⟩
    · refine ⟨continuousOn_vol_inv hb, b⁻¹, 0, fun x hx => ?_⟩
      have := vol_pos hb hx
      simp only [massAt, pow_zero, mul_one]
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ hb (by unfold vol; linarith [hS hx])
    · refine ⟨(continuous_line j).continuousOn, 1, 1, fun x hx => ?_⟩
      simp only [massAt]
      rw [abs_of_nonneg (line_nonneg hx j)]
      linarith [line_le hx j]) P
  set K : ℝ := |C| * (2 ^ N * N.factorial * exp (1 / 2)) * (b ^ (-(d / 2)) * exp b)
  have hp := integrableOn_prod (n := n) (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0)
  refine Integrable.mono' (hp.const_mul K) (ContinuousOn.aestronglyMeasurable
    (hc.mul ((continuousOn_vol_rpow hb _).mul (ContinuousOn.rexp (ContinuousOn.neg
      (ContinuousOn.div (by fun_prop) continuous_vol.continuousOn
        fun x hx => (vol_pos hb hx).ne'))))) measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have h0 := hS hx
  have hV := vol_pos hb hx
  have e1 : (1 + ∑ i, x i) ^ N ≤ 2 ^ N * N.factorial * (exp (1 / 2) * exp ((∑ i, x i) / 2)) := by
    have := pow_div_factorial_le_exp (x := (1 + ∑ i, x i) / 2) (by linarith) N
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at this
    rw [← exp_add, ← add_div]
    linarith
  have e2 : massW d b x ≤ b ^ (-(d / 2)) * (exp b * exp (-∑ i, x i)) := by
    rw [massW, ← exp_add]
    refine mul_le_mul (rpow_le_rpow_of_nonpos hb ?_ (by linarith)) (exp_le_exp.2 ?_)
      (exp_pos _).le (by positivity)
    · unfold vol; linarith
    · rw [neg_le, le_div_iff₀ hV, vol]
      nlinarith [sq_nonneg b]
  have hW : 0 ≤ massW d b x := by unfold massW; positivity
  have e3 : ∏ i, exp (-(1 / 2) * x i) = exp ((∑ i, x i) / 2) * exp (-∑ i, x i) := by
    rw [← exp_sum, ← Finset.mul_sum, ← exp_add]; ring_nf
  rw [norm_mul, norm_eq_abs, norm_of_nonneg hW, e3]
  calc _ ≤ (|C| * (2 ^ N * N.factorial * (exp (1 / 2) * exp ((∑ i, x i) / 2)))) *
        (b ^ (-(d / 2)) * (exp b * exp (-∑ i, x i))) := by
        refine mul_le_mul ((hC x hx).trans ?_) e2 hW (by positivity)
        exact mul_le_mul (le_abs_self C) e1 (by positivity) (abs_nonneg C)
    _ = _ := by simp only [K]; ring

theorem integrableOn_vol (hn : 0 < n) (hd : n < d / 2) (hb : 0 < b) :
    IntegrableOn (fun x : Fin n → ℝ => vol b x ^ (-(d / 2))) (orth (Fin n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := integrableOn_prod (n := n)
    (OneFix.integral_shift (s := d / 2 / n) (by rwa [lt_div_iff₀ hn', one_mul]) one_pos).1
  refine Integrable.mono' (hp.const_mul (min 1 b ^ (-(d / 2)))) ((continuousOn_vol_rpow hb
    _).aestronglyMeasurable measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have hx' := mem_orth.1 hx
  have h0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx' i).le
  have hm : 0 < min 1 b := by positivity
  have h1 : min 1 b * (1 + ∑ i, x i) ≤ vol b x := by
    unfold vol
    nlinarith [min_le_left 1 b, min_le_right 1 b]
  have h2 : ∏ i, (1 + x i) ≤ (1 + ∑ i, x i) ^ n := by
    calc ∏ i, (1 + x i) ≤ ∏ _i : Fin n, (1 + ∑ i, x i) := by
          gcongr with i _
          · exact fun i _ => by linarith [hx' i]
          · exact Finset.single_le_sum (fun i _ => (hx' i).le) (Finset.mem_univ i)
      _ = _ := by simp
  have hP : 0 < ∏ i, (1 + x i) := Finset.prod_pos fun i _ => by linarith [hx' i]
  rw [norm_of_nonneg (rpow_nonneg (vol_pos hb hx).le _), finsetProd_rpow _ _ fun i _ => by
    linarith [hx' i]]
  calc vol b x ^ (-(d / 2)) ≤ (min 1 b * (1 + ∑ i, x i)) ^ (-(d / 2)) :=
        rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = min 1 b ^ (-(d / 2)) * ((1 + ∑ i, x i) ^ n) ^ (-(d / 2 / n)) := by
        rw [mul_rpow hm.le (by positivity), ← rpow_natCast (1 + ∑ i, x i), ← rpow_mul
          (by positivity)]
        congr 2; field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hP h2 ?_) (by positivity)
        have : 0 ≤ d / 2 / n := div_nonneg (by linarith) hn'.le
        linarith

/-- **Convergence of a sharp one-loop block** with `n` lines, for `d > 2 n`. -/
theorem integrableOn_sharp (hn : 0 < n) (hd : n < d / 2) (hb : 0 < b) (P : CPoly) :
    IntegrableOn (fun x : Fin n → ℝ => (P.eval fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)))
      (orth (Fin n)) := by
  obtain ⟨hc, C, hC⟩ := eval_induction
    (fun f : (Fin n → ℝ) → ℝ => ContinuousOn f (orth (Fin n)) ∧
      ∃ C : ℝ, ∀ x ∈ orth (Fin n), |f x| ≤ C)
    (fun c => ⟨continuousOn_const, |c|, fun x _ => le_rfl⟩)
    (fun f g ⟨hf, C, h⟩ ⟨hg, D, k⟩ => ⟨hf.add hg, C + D, fun x hx =>
      (abs_add_le _ _).trans (add_le_add (h x hx) (k x hx))⟩)
    (fun f g ⟨hf, C, h⟩ ⟨hg, D, k⟩ => ⟨hf.mul hg, C * D, fun x hx => by
      rw [abs_mul]
      exact mul_le_mul (h x hx) (k x hx) (abs_nonneg _) ((abs_nonneg _).trans (h x hx))⟩)
    (v := fun x j => sharpAt d b j x) (fun i => by
    rcases i with _ | _ | _ | j
    · exact ⟨continuousOn_const, |d / 2|, fun x _ => by simp [sharpAt]⟩
    · exact ⟨continuousOn_const, |b|, fun x _ => by simp [sharpAt]⟩
    · refine ⟨continuousOn_vol_inv hb, b⁻¹, fun x hx => ?_⟩
      have := vol_pos hb hx
      simp only [sharpAt]
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ hb (by
        unfold vol; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (mem_orth.1 hx i).le])
    · refine ⟨(continuous_line j).continuousOn.div continuous_vol.continuousOn
        fun x hx => (vol_pos hb hx).ne', 1, fun x hx => ?_⟩
      have := vol_pos hb hx
      simp only [sharpAt]
      rw [abs_of_nonneg (div_nonneg (line_nonneg hx j) this.le), div_le_one this]
      unfold vol
      linarith [line_le hx j]) P
  refine Integrable.bdd_mul (integrableOn_vol hn hd hb)
    (hc.aestronglyMeasurable measurableSet_orth) (c := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  exact hC x hx

/-! ### The blocks -/

theorem hasDerivAt_massAt (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (k : Fin n) (i : ℕ) :
    HasDerivAt (fun t => massAt d b i (Function.update x k t))
      ((x k)⁻¹ * ((massTab n).datom k i).eval fun j => massAt d b j x) (x k) := by
  have hk : x k ≠ 0 := (mem_orth.1 hx k).ne'
  rcases i with _ | _ | _ | j
  · simpa [massAt, massTab, eval_nil] using hasDerivAt_const (x k) (d / 2)
  · simpa [massAt, massTab, eval_nil] using hasDerivAt_const (x k) b
  · refine (hasDerivAt_inv (vol_pos hb hx) k).congr_deriv ?_
    simp [massTab, eval_cons, eval_nil, eval_madd, eval_var, Mono.eval, massAt, line_fin, hk]
  · refine (hasDerivAt_line x k j).congr_deriv ?_
    by_cases h : j = k <;>
      simp [massTab, h, eval_cons, eval_nil, eval_var, massAt, line_fin, hk]

theorem hasDerivAt_massW (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (k : Fin n) :
    HasDerivAt (fun t => massW d b (Function.update x k t))
      ((x k)⁻¹ * (((massTab n).dlog k).eval fun j => massAt d b j x) * massW d b x) (x k) := by
  have hk : x k ≠ 0 := (mem_orth.1 hx k).ne'
  have hV := vol_pos hb hx
  have h1 := ((hasDerivAt_vol (b := b) x k).rpow_const (p := -(d / 2))
    (.inl (by simpa using hV.ne'))).fun_mul
    ((((hasDerivAt_sum x k).fun_pow 2).fun_div (hasDerivAt_vol (b := b) x k)
      (by simpa using hV.ne')).fun_neg.exp)
  refine h1.congr_deriv ?_
  have e1 : ∑ i ∈ Finset.range n, ((-2 : ℤ) : ℝ) * (x k * (line x i * (vol b x)⁻¹)) =
      -2 * x k * (vol b x)⁻¹ * ∑ i, x i := by
    rw [← sum_line, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have e2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((1 : ℤ) : ℝ) *
      (x k * (line x i * (line x j * (vol b x)⁻¹ ^ 2))) =
      x k * (vol b x)⁻¹ ^ 2 * (∑ i, x i) ^ 2 := by
    rw [← sum_line, sq (∑ i ∈ Finset.range n, line x i), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [massTab, eval_cons, eval_append, eval_map_range, eval_flatMap_range, eval_madd,
    eval_var, massAt, line_fin, Mono.eval, massW, Function.update_eq_self, rpow_sub_one hV.ne',
    pow_zero, pow_one, one_mul, mul_one, e1, e2]
  field_simp
  push_cast
  ring

theorem massTab_rels (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) :
    ∀ r ∈ (massTab n).rels, (r.eval fun j => massAt d b j x) = 0 := fun r hr => by
  have hV := vol_pos hb hx
  obtain rfl := List.mem_singleton.1 hr
  simp only [eval_cons, eval_map_range, eval_madd, eval_var, massAt, Mono.eval, pow_zero, pow_one,
    one_mul, mul_one, Int.cast_one, ← Finset.sum_mul, sum_line]
  field_simp
  unfold vol
  push_cast
  ring

theorem hasDerivAt_sharpAt (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (k : Fin n)
    (i : ℕ) : HasDerivAt (fun t => sharpAt d b i (Function.update x k t))
      ((x k)⁻¹ * ((sharpTab n).datom k i).eval fun j => sharpAt d b j x) (x k) := by
  have hk : x k ≠ 0 := (mem_orth.1 hx k).ne'
  have hV := vol_pos hb hx
  rcases i with _ | _ | _ | j
  · simpa [sharpAt, sharpTab, eval_nil] using hasDerivAt_const (x k) (d / 2)
  · simpa [sharpAt, sharpTab, eval_nil] using hasDerivAt_const (x k) b
  · refine (hasDerivAt_inv hV k).congr_deriv ?_
    simp [sharpTab, eval_cons, eval_nil, eval_madd, eval_var, Mono.eval, sharpAt, line_fin]
    field_simp
  · refine ((hasDerivAt_line x k j).fun_div (hasDerivAt_vol (b := b) x k)
      (by simpa using hV.ne')).congr_deriv ?_
    by_cases h : j = k <;>
      simp [sharpTab, h, eval_cons, eval_nil, eval_madd, eval_var, sharpAt, line_fin] <;>
      field_simp
    ring

theorem hasDerivAt_sharpW (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) (k : Fin n) :
    HasDerivAt (fun t => vol b (Function.update x k t) ^ (-(d / 2)))
      ((x k)⁻¹ * (((sharpTab n).dlog k).eval fun j => sharpAt d b j x) * vol b x ^ (-(d / 2)))
      (x k) := by
  have hk : x k ≠ 0 := (mem_orth.1 hx k).ne'
  have hV := vol_pos hb hx
  refine ((hasDerivAt_vol (b := b) x k).rpow_const (p := -(d / 2))
    (.inl (by simpa using hV.ne'))).congr_deriv ?_
  simp [sharpTab, eval_cons, eval_nil, eval_madd, eval_var, Mono.eval, sharpAt, line_fin,
    rpow_sub_one hV.ne']
  field_simp

theorem sharpTab_rels (hb : 0 < b) {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) :
    ∀ r ∈ (sharpTab n).rels, (r.eval fun j => sharpAt d b j x) = 0 := fun r hr => by
  have hV := vol_pos hb hx
  obtain rfl := List.mem_singleton.1 hr
  simp only [eval_cons, eval_map_range, eval_var, sharpAt, Mono.eval, pow_zero, pow_one, one_mul,
    mul_one, Int.cast_one, ← Finset.sum_div, sum_line]
  field_simp
  unfold vol
  push_cast
  ring

/-- **The massive one-loop block** with `n` electron lines at the photon parameter `b`. -/
noncomputable def massBlock (n : ℕ) (hd : 0 ≤ d) (hb : 0 < b) : Block (massTab n) where
  atom := massAt d b
  w := massW d b
  deriv_atom _ hx := hasDerivAt_massAt hb hx
  deriv_w _ hx := hasDerivAt_massW hb hx
  integrable := integrableOn_mass hd hb
  rels_zero _ hx := massTab_rels hb hx
  atom_const i hi x _ y _ := by
    simp only [massTab, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl

/-- **The sharp one-loop block** with `n` electron lines at the photon parameter `b`. -/
noncomputable def sharpBlock (n : ℕ) (hn : 0 < n) (hd : n < d / 2) (hb : 0 < b) :
    Block (sharpTab n) where
  atom := sharpAt d b
  w x := vol b x ^ (-(d / 2))
  deriv_atom _ hx := hasDerivAt_sharpAt hb hx
  deriv_w _ hx := hasDerivAt_sharpW hb hx
  integrable := integrableOn_sharp hn hd hb
  rels_zero _ hx := sharpTab_rels hb hx
  atom_const i hi x _ y _ := by
    simp only [sharpTab, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl

end QED.ThreeLoopE.OneBlock
