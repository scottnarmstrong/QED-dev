/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELetterBlock
public import QED.ThreeLoopE.SetEOneBlock
import Mathlib.Tactic.FieldSimp

/-!
# The massive two-loop block of the letter engine

Electron lines on the mass shell with integer loop momenta `q k`, photon parameters `a, b > 0`. Let
`A = diag (a, b) + Σ x k q k (q k)ᵀ`, `H = Σ x k q k`, `R = A⁻¹` and `S = R H`. The weight is
`det A ^ (-s) * exp (-H · S)`, the density of the block at fixed photon parameters.

`massTwoTab q`: the atoms are the parameters `x k`, then `a, b, R₀₀, R₁₁, S₁, S₀, R₀₁, s` (this
order packs well in `LetterCert.packedCheck`), with the relations `A S = H` and `A R = 1`.
`massTwoBlock`: the block, for `s ≥ 0` and lines whose momenta have nonnegative components, not both
zero. The exponent is at least `ε Σ x k - ε² (a + b)`, so it dominates every polynomial in the
atoms (`massTwo_exp_le`).
-/

@[expose] public section

open MeasureTheory Set QED.DimReg.DilVal QED.Algebra.IBPCert

namespace QED.ThreeLoopE.Engine

/-! ### The table -/

section Table

open CPoly

variable (q : List (ℤ × ℤ))

/-- The atom `R₀₀, R₀₁, R₁₁` for `j = 0, 1, 2`. -/
def mtR (j : ℕ) : CPoly :=
  atomP (q.length + match j with | 0 => 2 | 1 => 6 | _ => 3)

/-- The atom `S₀, S₁` for `j = 0, 1`. -/
def mtS (j : ℕ) : CPoly :=
  atomP (q.length + match j with | 0 => 5 | _ => 4)

/-- `(R q k)ⱼ`. -/
def mtRq (k j : ℕ) : CPoly := vtxLin (q.getD k (0, 0)) (mtR q j) (mtR q (j + 1))

/-- `q k · S`. -/
def mtQS (k : ℕ) : CPoly := vtxLin (q.getD k (0, 0)) (mtS q 0) (mtS q 1)

/-- `x k * ∂ₖ` of `R i j`. -/
def mtDR (k i j : ℕ) : CPoly := smul (-1) (mul (atomP k) (mul (mtRq q k i) (mtRq q k j)))

/-- `x k * ∂ₖ` of `S j`. -/
def mtDS (k j : ℕ) : CPoly :=
  mul (atomP k) (add (mtRq q k j) (smul (-1) (mul (mtRq q k j) (mtQS q k))))

/-- `x k * ∂ₖ` of the atoms. -/
def mtDatom (k i : ℕ) : CPoly :=
  bif Nat.blt i q.length then bif Nat.beq i k then atomP k else [] else
    match i - q.length with
    | 2 => mtDR q k 0 0
    | 3 => mtDR q k 1 1
    | 4 => mtDS q k 1
    | 5 => mtDS q k 0
    | 6 => mtDR q k 0 1
    | _ => []

/-- `Σ c (q k) * x k`. -/
def mtSum (c : ℤ × ℤ → ℤ) : CPoly :=
  (List.range q.length).flatMap fun k => smul (c (q.getD k (0, 0))) (atomP k)

/-- `C - (A V)ᵢ` for the vector `V`. -/
def mtRel (i : ℕ) (C V0 V1 : CPoly) : CPoly :=
  let A0 := match i with
    | 0 => atomP q.length ++ mtSum q fun k => k.1 * k.1
    | _ => mtSum q fun k => k.1 * k.2
  let A1 := match i with
    | 0 => mtSum q fun k => k.1 * k.2
    | _ => atomP (q.length + 1) ++ mtSum q fun k => k.2 * k.2
  norm (C ++ smul (-1) (mul A0 V0) ++ smul (-1) (mul A1 V1))

/-- The table of the massive two-loop block with the line momenta `q`. -/
def massTwoTab : Table where
  n := q.length
  datom := mtDatom q
  dlog k := add (smul (-1) (mul (atomP k) (mul (atomP (q.length + 7))
      (vtxLin (q.getD k (0, 0)) (mtRq q k 0) (mtRq q k 1)))))
    (mul (atomP k) (add (smul (-2) (mtQS q k)) (mul (mtQS q k) (mtQS q k))))
  rels := [mtRel q 0 (mtSum q Prod.fst) (mtS q 0) (mtS q 1),
    mtRel q 1 (mtSum q Prod.snd) (mtS q 0) (mtS q 1),
    mtRel q 0 [([], 1)] (mtR q 0) (mtR q 1), mtRel q 0 [] (mtR q 1) (mtR q 2),
    mtRel q 1 [] (mtR q 0) (mtR q 1), mtRel q 1 [([], 1)] (mtR q 1) (mtR q 2)]
  consts := [q.length, q.length + 1, q.length + 7]

end Table

/-! ### The means and the exponent -/

section Means

variable {n : ℕ} (u v : Fin n → ℝ) (a b : ℝ) (x : Fin n → ℝ)

/-- `S₀, S₁` for `j = 0, 1`. -/
noncomputable def loopS (j : ℕ) : ℝ :=
  loopR u v a b x j * ∑ i, x i * u i + loopR u v a b x (j + 1) * ∑ i, x i * v i

/-- `q k · S`. -/
noncomputable def loopQS (k : Fin n) : ℝ := u k * loopS u v a b x 0 + v k * loopS u v a b x 1

/-- The exponent `H · S`. -/
noncomputable def loopF : ℝ :=
  (∑ i, x i * u i) * loopS u v a b x 0 + (∑ i, x i * v i) * loopS u v a b x 1

variable {u v a b x}

theorem hasDerivAt_lin' (f : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => ∑ i, Function.update x k t i * f i) (f k) (x k) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasDerivAt
      (fun t => Function.update x k t i * f i) (if i = k then f k else 0) (x k) := fun i _ => by
    by_cases hi : i = k
    · subst hi; simpa using (hasDerivAt_id' (x i)).mul_const (f i)
    · simpa [hi] using hasDerivAt_const (x k) (x i * f i)
  simpa using HasDerivAt.fun_sum h

/-- `q k · S` through `R q k` and `H`. -/
theorem loopQS_eq (k : Fin n) : loopQS u v a b x k =
    loopRq u v a b x k 0 * ∑ i, x i * u i + loopRq u v a b x k 1 * ∑ i, x i * v i := by
  simp only [loopQS, loopS, loopRq]; ring

theorem hasDerivAt_loopS (h : loopU u v a b x ≠ 0) (k : Fin n) {j : ℕ} (hj : j < 2) :
    HasDerivAt (fun t => loopS u v a b (Function.update x k t) j)
      (loopRq u v a b x k j * (1 - loopQS u v a b x k)) (x k) := by
  have h1 := ((hasDerivAt_loopR h k j 0 hj two_pos).fun_mul (hasDerivAt_lin' (x := x) u k)).fun_add
    ((hasDerivAt_loopR h k j 1 hj one_lt_two).fun_mul (hasDerivAt_lin' (x := x) v k))
  simp only [Function.update_eq_self, add_zero] at h1
  refine h1.congr_deriv ?_
  rw [loopQS_eq]
  interval_cases j <;> simp only [loopRq] <;> ring

theorem hasDerivAt_loopF (h : loopU u v a b x ≠ 0) (k : Fin n) :
    HasDerivAt (fun t => loopF u v a b (Function.update x k t))
      (2 * loopQS u v a b x k - loopQS u v a b x k ^ 2) (x k) := by
  have h1 := ((hasDerivAt_lin' (x := x) u k).fun_mul (hasDerivAt_loopS h k two_pos)).fun_add
    ((hasDerivAt_lin' (x := x) v k).fun_mul (hasDerivAt_loopS h k one_lt_two))
  simp only [Function.update_eq_self] at h1
  refine h1.congr_deriv ?_
  have e := loopQS_eq (u := u) (v := v) (a := a) (b := b) (x := x) k
  have e' : loopQS u v a b x k = u k * loopS u v a b x 0 + v k * loopS u v a b x 1 := rfl
  linear_combination (-1 : ℝ) * e' + (loopQS u v a b x k - 1) * e

/-- Completing the square: every vector gives a lower bound of the exponent. -/
theorem le_loopF (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (y : ℝ) :
    (∑ i, x i * (2 * (y * (u i + v i)) - (y * (u i + v i)) ^ 2)) - y ^ 2 * (a + b) ≤
      loopF u v a b x := by
  have hU := loopU_pos (u := u) (v := v) ha hb hx
  have p0 : 0 < loop00 u a x := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun i _ => by have := hx i; positivity)
  have e0 : ∑ i, x i * (2 * (y * (u i + v i)) - (y * (u i + v i)) ^ 2) =
      2 * y * (∑ i, x i * u i + ∑ i, x i * v i) - y ^ 2 * (∑ i, x i * u i ^ 2 +
        2 * ∑ i, x i * (u i * v i) + ∑ i, x i * v i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e0]
  have hF : loopF u v a b x = ((∑ i, x i * u i) ^ 2 * loop11 v b x -
      2 * (∑ i, x i * u i) * (∑ i, x i * v i) * loop01 u v x +
        (∑ i, x i * v i) ^ 2 * loop00 u a x) / loopU u v a b x := by
    simp only [loopF, loopS, loopR]; ring
  rw [hF, le_div_iff₀ hU]
  set h0 := ∑ i, x i * u i
  set h1 := ∑ i, x i * v i
  have e1 : ∑ i, x i * u i ^ 2 = loop00 u a x - a := by unfold loop00; ring
  have e2 : ∑ i, x i * v i ^ 2 = loop11 v b x - b := by unfold loop11; ring
  have e3 : ∑ i, x i * (u i * v i) = loop01 u v x := rfl
  rw [e1, e2, e3]
  set A := loop00 u a x
  set B := loop11 v b x
  set C := loop01 u v x
  have hU' : loopU u v a b x = A * B - C ^ 2 := rfl
  rw [hU'] at hU ⊢
  have key : 0 ≤ A * (B * (h0 - y * (A + C)) ^ 2 -
      2 * C * (h0 - y * (A + C)) * (h1 - y * (C + B)) + A * (h1 - y * (C + B)) ^ 2) := by
    have : A * (B * (h0 - y * (A + C)) ^ 2 -
        2 * C * (h0 - y * (A + C)) * (h1 - y * (C + B)) + A * (h1 - y * (C + B)) ^ 2) =
          (A * (h1 - y * (C + B)) - C * (h0 - y * (A + C))) ^ 2 +
            (A * B - C ^ 2) * (h0 - y * (A + C)) ^ 2 := by ring
    rw [this]; positivity
  have key2 := nonneg_of_mul_nonneg_right key p0
  nlinarith [key2]

theorem continuousOn_loopS (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    ContinuousOn (fun x => loopS u v a b x j) (orth (Fin n)) := by
  unfold loopS
  exact ((continuousOn_loopR ha hb j).mul (by fun_prop)).add
    ((continuousOn_loopR ha hb (j + 1)).mul (by fun_prop))

theorem continuousOn_loopF (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x => loopF u v a b x) (orth (Fin n)) := by
  unfold loopF
  exact (ContinuousOn.mul (by fun_prop) (continuousOn_loopS ha hb 0)).add
    (ContinuousOn.mul (by fun_prop) (continuousOn_loopS ha hb 1))

theorem abs_lin_le (hx : ∀ i, 0 < x i) (f : Fin n → ℝ) :
    |∑ i, x i * f i| ≤ (∑ i, |f i|) * ∑ i, x i := by
  have h0 : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_pos (hx i), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    (hx i).le

theorem abs_loopS_le (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i) (j : ℕ) :
    |loopS u v a b x j| ≤
      ((1 / a + 1 / b) * (∑ i, |u i| + ∑ i, |v i|)) * (1 + ∑ i, x i) ^ 1 := by
  have h0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).le
  have h1 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hR := abs_loopR_le (u := u) (v := v) ha hb hx
  have h3 : 0 ≤ 1 / a + 1 / b := by positivity
  unfold loopS
  calc _ ≤ (1 / a + 1 / b) * ((∑ i, |u i|) * ∑ i, x i) +
        (1 / a + 1 / b) * ((∑ i, |v i|) * ∑ i, x i) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        all_goals
          rw [abs_mul]
          exact mul_le_mul (hR _) (abs_lin_le hx _) (abs_nonneg _) h3
    _ = ((1 / a + 1 / b) * (∑ i, |u i| + ∑ i, |v i|)) * ∑ i, x i := by ring
    _ ≤ _ := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h3 (add_nonneg h1 h2))

end Means

/-! ### Convergence -/

/-- A continuous function of polynomial growth is integrable against a weight that decays
exponentially. -/
theorem integrableOn_of_growth {n : ℕ} {f w : (Fin n → ℝ) → ℝ} {C K ε : ℝ} {N : ℕ} (hε : 0 < ε)
    (hf : ContinuousOn f (orth (Fin n))) (hw : ContinuousOn w (orth (Fin n)))
    (hC : ∀ x ∈ orth (Fin n), |f x| ≤ C * (1 + ∑ i, x i) ^ N)
    (hK : ∀ x ∈ orth (Fin n), |w x| ≤ K * Real.exp (-(ε * ∑ i, x i))) :
    IntegrableOn (fun x => f x * w x) (orth (Fin n)) := by
  have hp := OneBlock.integrableOn_prod (n := n)
    (integrableOn_exp_mul_Ioi (a := -(ε / 2)) (by linarith) 0)
  set M : ℝ := |C| * ((2 / ε) ^ N * N.factorial * Real.exp (ε / 2)) * |K|
  refine Integrable.mono' (hp.const_mul M)
    ((hf.mul hw).aestronglyMeasurable measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have h0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (mem_orth.1 hx i).le
  have e1 : (1 + ∑ i, x i) ^ N ≤
      (2 / ε) ^ N * N.factorial * (Real.exp (ε / 2) * Real.exp (ε / 2 * ∑ i, x i)) := by
    have h1 := Real.pow_div_factorial_le_exp (x := ε / 2 * (1 + ∑ i, x i)) (by positivity) N
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [← Real.exp_add, show ε / 2 + ε / 2 * ∑ i, x i = ε / 2 * (1 + ∑ i, x i) by ring]
    have h2 : (2 / ε) ^ N * (ε / 2) ^ N = 1 := by
      rw [← mul_pow, show 2 / ε * (ε / 2) = 1 by field_simp, one_pow]
    calc (1 + ∑ i, x i) ^ N = (2 / ε) ^ N * ((ε / 2) ^ N * (1 + ∑ i, x i) ^ N) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 / ε) ^ N * (Real.exp (ε / 2 * (1 + ∑ i, x i)) * N.factorial) := by gcongr
      _ = _ := by ring
  have e3 : ∏ i, Real.exp (-(ε / 2) * x i) =
      Real.exp (ε / 2 * ∑ i, x i) * Real.exp (-(ε * ∑ i, x i)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]; ring_nf
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, e3]
  calc _ ≤ (|C| * ((2 / ε) ^ N * N.factorial * (Real.exp (ε / 2) *
          Real.exp (ε / 2 * ∑ i, x i)))) * (|K| * Real.exp (-(ε * ∑ i, x i))) := by
        refine mul_le_mul ((hC x hx).trans ?_) ((hK x hx).trans ?_) (abs_nonneg _) (by positivity)
        · exact mul_le_mul (le_abs_self C) e1 (by positivity) (abs_nonneg C)
        · exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
    _ = _ := by simp only [M]; ring

/-- Polynomials in atoms of polynomial growth have polynomial growth. -/
theorem growth_eval {n : ℕ} {f : (Fin n → ℝ) → ℕ → ℝ} (h : ∀ i, ContinuousOn (fun x => f x i)
      (orth (Fin n)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin n), |f x i| ≤ C * (1 + ∑ i, x i) ^ N)
    (P : CPoly) : ContinuousOn (fun x => P.eval (f x)) (orth (Fin n)) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin n), |P.eval (f x)| ≤ C * (1 + ∑ i, x i) ^ N := by
  have hS {x : Fin n → ℝ} (hx : x ∈ orth (Fin n)) : 0 ≤ ∑ i, x i :=
    Finset.sum_nonneg fun i _ => (mem_orth.1 hx i).le
  exact OneBlock.eval_induction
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
        ((abs_nonneg _).trans (h x hx))).trans_eq (by ring)⟩) h P

/-! ### The block -/

section Block

open CPoly

variable (q : List (ℤ × ℤ)) (a b s : ℝ)

/-- The atoms of `massTwoTab`. -/
noncomputable def mtAtom (i : ℕ) (x : Fin q.length → ℝ) : ℝ :=
  if h : i < q.length then x ⟨i, h⟩ else
    match i - q.length with
    | 0 => a
    | 1 => b
    | 2 => loopR (vtxU q) (vtxV q) a b x 0
    | 3 => loopR (vtxU q) (vtxV q) a b x 2
    | 4 => loopS (vtxU q) (vtxV q) a b x 1
    | 5 => loopS (vtxU q) (vtxV q) a b x 0
    | 6 => loopR (vtxU q) (vtxV q) a b x 1
    | 7 => s
    | _ => 0

/-- The weight of the block. -/
noncomputable def massTwoW (x : Fin q.length → ℝ) : ℝ :=
  loopU (vtxU q) (vtxV q) a b x ^ (-s) * Real.exp (-loopF (vtxU q) (vtxV q) a b x)

variable {q a b s}

theorem mtAtom_x (k : Fin q.length) (x : Fin q.length → ℝ) : mtAtom q a b s k x = x k := by
  simp [mtAtom]

theorem mtAtom_add (i : ℕ) (x : Fin q.length → ℝ) : mtAtom q a b s (q.length + i) x =
    match i with
    | 0 => a
    | 1 => b
    | 2 => loopR (vtxU q) (vtxV q) a b x 0
    | 3 => loopR (vtxU q) (vtxV q) a b x 2
    | 4 => loopS (vtxU q) (vtxV q) a b x 1
    | 5 => loopS (vtxU q) (vtxV q) a b x 0
    | 6 => loopR (vtxU q) (vtxV q) a b x 1
    | 7 => s
    | _ => 0 := by
  rw [mtAtom, dite_eq_right (by omega), Nat.add_sub_cancel_left]

variable (x : Fin q.length → ℝ)

theorem eval_mtR {j : ℕ} (hj : j < 3) : (mtR q j).eval (fun i => mtAtom q a b s i x) =
    loopR (vtxU q) (vtxV q) a b x j := by
  interval_cases j <;> simp only [mtR, eval_atomP, mtAtom_add]

theorem eval_mtS {j : ℕ} (hj : j < 2) : (mtS q j).eval (fun i => mtAtom q a b s i x) =
    loopS (vtxU q) (vtxV q) a b x j := by
  interval_cases j <;> simp only [mtS, eval_atomP, mtAtom_add]

theorem eval_mtRq (k : Fin q.length) {j : ℕ} (hj : j < 2) :
    (mtRq q k j).eval (fun i => mtAtom q a b s i x) = loopRq (vtxU q) (vtxV q) a b x k j := by
  rw [mtRq, eval_vtxLin, eval_mtR x (by omega), eval_mtR x (by omega)]; rfl

theorem eval_mtQS (k : Fin q.length) :
    (mtQS q k).eval (fun i => mtAtom q a b s i x) = loopQS (vtxU q) (vtxV q) a b x k := by
  rw [mtQS, eval_vtxLin, eval_mtS x two_pos, eval_mtS x one_lt_two]; rfl

theorem eval_mtSum (c : ℤ × ℤ → ℤ) : (mtSum q c).eval (fun i => mtAtom q a b s i x) =
    ∑ k : Fin q.length, x k * (c (q.getD k (0, 0)) : ℝ) := by
  rw [mtSum, OneBlock.eval_flatMap_range, Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [eval_smul, eval_atomP, mtAtom_x, mul_comm]

theorem hasDerivAt_mtAtom {x : Fin q.length → ℝ} (hU : loopU (vtxU q) (vtxV q) a b x ≠ 0)
    {k : Fin q.length} (h0 : x k ≠ 0) (i : ℕ) :
    HasDerivAt (fun t => mtAtom q a b s i (Function.update x k t))
      ((x k)⁻¹ * (mtDatom q k i).eval fun j => mtAtom q a b s j x) (x k) := by
  have hR (i j : ℕ) (hi : i < 2) (hj : j < 2) :
      HasDerivAt (fun t => loopR (vtxU q) (vtxV q) a b (Function.update x k t) (i + j))
        ((x k)⁻¹ * (mtDR q k i j).eval fun j => mtAtom q a b s j x) (x k) := by
    refine (hasDerivAt_loopR hU k i j hi hj).congr_deriv ?_
    rw [mtDR, eval_smul, eval_mul, eval_mul, eval_atomP, mtAtom_x, eval_mtRq x k hi,
      eval_mtRq x k hj]
    push_cast; field_simp
  have hS (j : ℕ) (hj : j < 2) :
      HasDerivAt (fun t => loopS (vtxU q) (vtxV q) a b (Function.update x k t) j)
        ((x k)⁻¹ * (mtDS q k j).eval fun j => mtAtom q a b s j x) (x k) := by
    refine (hasDerivAt_loopS hU k hj).congr_deriv ?_
    rw [mtDS, eval_mul, eval_add, eval_smul, eval_mul, eval_atomP, mtAtom_x, eval_mtRq x k hj,
      eval_mtQS x k]
    push_cast; field_simp; ring
  by_cases hi : i < q.length
  · have hb : Nat.blt i q.length = true := Nat.ble_eq_true_of_le hi
    have e : ∀ y, mtAtom q a b s i y = y ⟨i, hi⟩ := fun y => mtAtom_x ⟨i, hi⟩ y
    simp only [e, mtDatom, hb, Bool.cond_true]
    by_cases hk : i = k
    · have hk' : (⟨i, hi⟩ : Fin q.length) = k := Fin.ext hk
      have h1 : Nat.beq i k = true := by rw [hk]; exact Nat.beq_refl _
      rw [hk', h1, Bool.cond_true, eval_atomP, mtAtom_x, inv_mul_cancel₀ h0]
      simpa using hasDerivAt_id' (x k)
    · have hk' : (⟨i, hi⟩ : Fin q.length) ≠ k := fun h => hk (congrArg Fin.val h)
      have h1 : Nat.beq i k = false := by
        rw [← Bool.not_eq_true]; exact fun h => hk (Nat.eq_of_beq_eq_true h)
      rw [h1, Bool.cond_false]
      simpa [hk'] using hasDerivAt_const (x k) (x ⟨i, hi⟩)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    have hb : Nat.blt (q.length + j) q.length = false := by
      rw [← Bool.not_eq_true]; exact fun h => hi (Nat.le_of_ble_eq_true h)
    simp only [mtAtom_add, mtDatom, hb, Bool.cond_false, Nat.add_sub_cancel_left]
    match j with
    | 0 => simpa using hasDerivAt_const (x k) a
    | 1 => simpa using hasDerivAt_const (x k) b
    | 2 => exact hR 0 0 two_pos two_pos
    | 3 => exact hR 1 1 one_lt_two one_lt_two
    | 4 => exact hS 1 one_lt_two
    | 5 => exact hS 0 two_pos
    | 6 => exact hR 0 1 two_pos one_lt_two
    | 7 => simpa using hasDerivAt_const (x k) s
    | j + 8 => simpa using hasDerivAt_const (x k) (0 : ℝ)

/-- The exponential of the block dominates all powers of the parameters. -/
theorem massTwo_exp_le (ha : 0 < a) (hb : 0 < b)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ orth (Fin q.length),
      ε * (∑ i, x i) - ε ^ 2 * (a + b) ≤ loopF (vtxU q) (vtxV q) a b x := by
  set T : ℝ := 1 + ∑ i, (vtxU q i + vtxV q i) with hT
  have h1 : ∀ i, 1 ≤ vtxU q i + vtxV q i := fun i => by
    have hm : q.getD i (0, 0) ∈ q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; exact List.getElem_mem i.2
    have := (hq _ hm).2.2
    unfold vtxU vtxV
    exact_mod_cast this
  have h2 : ∀ i, vtxU q i + vtxV q i ≤ T := fun i => by
    have := Finset.single_le_sum (f := fun i => vtxU q i + vtxV q i)
      (fun i _ => by linarith [h1 i]) (Finset.mem_univ i)
    linarith
  have hT0 : 0 < T := by
    have : 0 ≤ ∑ i, (vtxU q i + vtxV q i) := Finset.sum_nonneg fun i _ => by linarith [h1 i]
    linarith
  refine ⟨T⁻¹, by positivity, fun x hx => ?_⟩
  refine le_trans ?_ (le_loopF ha hb (mem_orth.1 hx) T⁻¹)
  rw [Finset.mul_sum]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _
  have h3 : T⁻¹ * (vtxU q i + vtxV q i) ≤ 1 := by
    rw [inv_mul_le_iff₀ hT0, mul_one]; exact h2 i
  have h4 : T⁻¹ ≤ T⁻¹ * (vtxU q i + vtxV q i) :=
    le_mul_of_one_le_right (by positivity) (h1 i)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mem_orth.1 hx i).le
  have h5 : 0 < T⁻¹ := by positivity
  nlinarith

theorem continuousOn_massTwoW (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (massTwoW q a b s) (orth (Fin q.length)) :=
  (continuousOn_loopU.rpow_const fun _ hx => .inl (loopU_pos ha hb (mem_orth.1 hx)).ne').mul
    (continuousOn_loopF ha hb).neg.rexp

/-- **Convergence**: every polynomial in the atoms is integrable against the weight. -/
theorem integrableOn_massTwo (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) (P : CPoly) :
    IntegrableOn (fun x => (P.eval fun j => mtAtom q a b s j x) * massTwoW q a b s x)
      (orth (Fin q.length)) := by
  obtain ⟨ε, hε, hF⟩ := massTwo_exp_le ha hb hq
  obtain ⟨hc, C, N, hC⟩ := growth_eval (f := fun x j => mtAtom q a b s j x) (fun i => by
    by_cases hi : i < q.length
    · have e : ∀ y, mtAtom q a b s i y = y ⟨i, hi⟩ := fun y => mtAtom_x ⟨i, hi⟩ y
      simp only [e]
      refine ⟨(continuous_apply _).continuousOn, 1, 1, fun x hx => ?_⟩
      have hx' := mem_orth.1 hx
      have := Finset.single_le_sum (fun i _ => (hx' i).le) (Finset.mem_univ (⟨i, hi⟩ : Fin _))
      rw [abs_of_pos (hx' _)]
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      simp only [mtAtom_add]
      have hR (j : ℕ) : ContinuousOn (fun x => loopR (vtxU q) (vtxV q) a b x j)
          (orth (Fin q.length)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin q.length),
            |loopR (vtxU q) (vtxV q) a b x j| ≤ C * (1 + ∑ i, x i) ^ N :=
        ⟨continuousOn_loopR ha hb j, 1 / a + 1 / b, 0, fun x hx => by
          simpa using abs_loopR_le (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx) j⟩
      have hS (j : ℕ) : ContinuousOn (fun x => loopS (vtxU q) (vtxV q) a b x j)
          (orth (Fin q.length)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin q.length),
            |loopS (vtxU q) (vtxV q) a b x j| ≤ C * (1 + ∑ i, x i) ^ N :=
        ⟨continuousOn_loopS ha hb j, _, 1, fun x hx => abs_loopS_le ha hb (mem_orth.1 hx) j⟩
      have hc (c : ℝ) : ContinuousOn (fun _ : Fin q.length → ℝ => c)
          (orth (Fin q.length)) ∧ ∃ (C : ℝ) (N : ℕ), ∀ x ∈ orth (Fin q.length),
            |c| ≤ C * (1 + ∑ i, x i) ^ N :=
        ⟨continuousOn_const, |c|, 0, fun x _ => by simp⟩
      match j with
      | 0 => exact hc a
      | 1 => exact hc b
      | 2 => exact hR 0
      | 3 => exact hR 2
      | 4 => exact hS 1
      | 5 => exact hS 0
      | 6 => exact hR 1
      | 7 => exact hc s
      | j + 8 => exact hc 0) P
  refine integrableOn_of_growth (K := (a * b) ^ (-s) * Real.exp (ε ^ 2 * (a + b))) hε hc
    (continuousOn_massTwoW ha hb) hC fun x hx => ?_
  have hU := loopU_ge (u := vtxU q) (v := vtxV q) ha hb (mem_orth.1 hx)
  have hab : 0 < a * b := mul_pos ha hb
  have h0 : 0 ≤ massTwoW q a b s x :=
    mul_nonneg (Real.rpow_nonneg (hab.le.trans hU) _) (Real.exp_pos _).le
  rw [abs_of_nonneg h0, massTwoW, mul_assoc, ← Real.exp_add]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hab hU (by linarith))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.rpow_nonneg hab.le _)
  linarith [hF x hx]

theorem hasDerivAt_massTwoW {x : Fin q.length → ℝ} (hU : 0 < loopU (vtxU q) (vtxV q) a b x)
    {k : Fin q.length} (h0 : x k ≠ 0) :
    HasDerivAt (fun t => massTwoW q a b s (Function.update x k t))
      ((x k)⁻¹ * (((massTwoTab q).dlog k).eval fun j => mtAtom q a b s j x) *
        massTwoW q a b s x) (x k) := by
  have h1 := (hasDerivAt_loopU hU.ne' k).rpow_const (p := -s)
    (.inl (by simpa only [Function.update_eq_self] using hU.ne'))
  have h2 := h1.fun_mul (hasDerivAt_loopF hU.ne' k).fun_neg.exp
  simp only [Function.update_eq_self] at h2
  refine h2.congr_deriv ?_
  have e7 : mtAtom q a b s (q.length + 7) x = s := mtAtom_add 7 x
  change _ = _ * (add (smul (-1) (mul (atomP k) (mul (atomP (q.length + 7))
      (vtxLin (q.getD k (0, 0)) (mtRq q k 0) (mtRq q k 1)))))
    (mul (atomP k) (add (smul (-2) (mtQS q k)) (mul (mtQS q k) (mtQS q k))))).eval _ * _
  simp only [eval_add, eval_smul, eval_mul, eval_vtxLin, eval_atomP, mtAtom_x, e7,
    eval_mtRq x k two_pos, eval_mtRq x k one_lt_two, eval_mtQS x k]
  rw [Real.rpow_sub_one hU.ne', massTwoW]
  simp only [vtxU, vtxV]
  push_cast
  field_simp
  ring

theorem massTwoTab_rels {x : Fin q.length → ℝ} (hU : loopU (vtxU q) (vtxV q) a b x ≠ 0) :
    ∀ r ∈ (massTwoTab q).rels, (r.eval fun j => mtAtom q a b s j x) = 0 := by
  have e0 : mtAtom q a b s q.length x = a := mtAtom_add 0 x
  have e1 : mtAtom q a b s (q.length + 1) x = b := mtAtom_add 1 x
  have r0 := eval_mtR (a := a) (b := b) (s := s) x (j := 0) (by omega)
  have r1 := eval_mtR (a := a) (b := b) (s := s) x (j := 1) (by omega)
  have r2 := eval_mtR (a := a) (b := b) (s := s) x (j := 2) (by omega)
  have s0 := eval_mtS (a := a) (b := b) (s := s) x two_pos
  have s1 := eval_mtS (a := a) (b := b) (s := s) x one_lt_two
  have a00 : a + ∑ k : Fin q.length, x k * (((q.getD k (0, 0)).1 * (q.getD k (0, 0)).1 : ℤ) : ℝ) =
      loop00 (vtxU q) a x := by
    simp only [loop00, vtxU]; congr 1
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have a01 : ∑ k : Fin q.length, x k * (((q.getD k (0, 0)).1 * (q.getD k (0, 0)).2 : ℤ) : ℝ) =
      loop01 (vtxU q) (vtxV q) x := by
    simp only [loop01, vtxU, vtxV]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have a11 : b + ∑ k : Fin q.length, x k * (((q.getD k (0, 0)).2 * (q.getD k (0, 0)).2 : ℤ) : ℝ) =
      loop11 (vtxV q) b x := by
    simp only [loop11, vtxV]; congr 1
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have h0 : ∑ k : Fin q.length, x k * ((q.getD k (0, 0)).1 : ℝ) = ∑ k, x k * vtxU q k := rfl
  have h1 : ∑ k : Fin q.length, x k * ((q.getD k (0, 0)).2 : ℝ) = ∑ k, x k * vtxV q k := rfl
  intro r hr
  simp only [massTwoTab, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mtRel, eval_norm, eval_append, eval_smul, eval_mul, eval_atomP, eval_mtSum, e0, e1,
      r0, r1, r2, s0, s1, a00, a01, a11, h0, h1, eval_cons, eval_nil, Mono.eval_nil, loopS, loopR]
    push_cast
    field_simp
    unfold loopU
    ring

/-- **The massive two-loop block.** -/
noncomputable def massTwoBlock (q : List (ℤ × ℤ)) (a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) : Block (massTwoTab q) where
  atom := mtAtom q a b s
  w := massTwoW q a b s
  deriv_atom := fun x hx k i =>
    hasDerivAt_mtAtom (loopU_pos ha hb (mem_orth.1 hx)).ne' (mem_orth.1 hx k).ne' i
  deriv_w := fun x hx k =>
    hasDerivAt_massTwoW (loopU_pos ha hb (mem_orth.1 hx)) (mem_orth.1 hx k).ne'
  integrable := integrableOn_massTwo ha hb hs hq
  rels_zero := fun x hx => massTwoTab_rels (loopU_pos ha hb (mem_orth.1 hx)).ne'
  atom_const i hi x hx y hy := by
    simp only [massTwoTab, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact (mtAtom_add 0 _).trans (mtAtom_add 0 _).symm
    · exact (mtAtom_add 1 _).trans (mtAtom_add 1 _).symm
    · exact (mtAtom_add 7 _).trans (mtAtom_add 7 _).symm

end Block

end QED.ThreeLoopE.Engine
