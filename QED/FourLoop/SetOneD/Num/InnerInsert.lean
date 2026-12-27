/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerTurn
public import QED.FourLoop.SetOneD.Num.InnerSymmetry
import QED.FourLoop.SetOneD.TraceMassRows
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops without photon in the dimension `d`

The integrals over the parameters of the electron lines of a loop without photon and with one or
two mass insertions are the elementary integrals `insertOne` and `insertTwo`, with the factor
`loopGamma d`: `mass_insert` and `double_insert`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.WickModel
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (massRow massExt massParam massRate cov mean expRest total
  carry gU_bare rate_bare cov_bare mean_bare linkMean)

noncomputable section

/-! ### The densities -/

/-- The density of a loop without photon, from its coefficients as functions of the inverse `i` of
the total parameter and of the fraction `x`. -/
def noneDens (d : ℝ) (q : ℝ → ℝ → Fin 4 → ℝ) (z : ℝ) (β : Fin 2 → ℝ) : ℝ :=
  let i := (β 0 + β 1)⁻¹
  expRest (β 0 - β 0 ^ 2 / (β 0 + β 1))
    (fun k => Real.exp (-(β 0 + β 1)) * ((β 0 + β 1) ^ (-d / 2) * q i (β 0 * i) k)) z

/-- The coefficients of the loop with one insertion. -/
def noneOne (d i x : ℝ) : Fin 4 → ℝ :=
  ![d + d * (d - 4) / 2 * i, d * x ^ 2 - 2 * d * x - 4 * x ^ 2 + 4 * x, 0, 0]

/-- The coefficients of the loop with two insertions after the external vertex. -/
def noneEnd (d i x : ℝ) : Fin 4 → ℝ :=
  ![d - 3 * d * i - d * (d ^ 2 - 4) / 4 * i ^ 2, -3 * d * x - 6 * x ^ 2 + 6 * x +
    (-d ^ 2 * x ^ 2 + d ^ 2 * x / 2 + 4 * x ^ 2 - 2 * x) * i, (d - 2) * x ^ 3 * (1 - x), 0]

/-- The coefficients of the loop with the external vertex between the two insertions. -/
def noneMid (d i x : ℝ) : Fin 4 → ℝ :=
  ![d + d * (d - 4) * i + d ^ 2 * (d + 2) / 4 * i ^ 2,
    2 * d * x ^ 2 - 2 * d * x - d - 8 * x ^ 2 + 8 * x +
      (d ^ 2 * x ^ 2 - d ^ 2 * x + d ^ 2 / 2 + 2 * d * x ^ 2 - 2 * d * x) * i,
    d * x ^ 2 * (1 - x) ^ 2, 0]

instance (m : ℕ) (T : Pairs) : Decidable (LowRows m T) := by
  unfold LowRows
  infer_instance

theorem table_congr {T : Pairs} (hT : LowRows 6 T) {d : ℝ} {c c' : Fin 9 → Fin 9 → ℝ}
    {μ μ' : Fin 9 → ℝ} (hc : ∀ i j : Fin 9, (i : ℕ) < 6 → (j : ℕ) < 6 → c' i j = c i j)
    (hm : ∀ i : Fin 9, (i : ℕ) < 6 → μ' i = μ i) (k : Fin 4) :
    (T.map fun r => polyAt r.1 d * pairCoeff d c' μ' r.2 k).sum =
      (T.map fun r => polyAt r.1 d * pairCoeff d c μ r.2 k).sum := by
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  obtain ⟨h1, h2⟩ := hT r hr
  rw [pairCoeff_signs (S := id) (u := 1) (one_mul 1) hc
    (fun i hi => (hm i hi).trans (one_mul _).symm) h1 h2, Prod.map_id, List.map_id]

/-- The density of a word, in the total parameter and the fraction. -/
theorem word_dens {m : ℕ} (hm : m ≤ 6) {l : List (Letter 0)} (hl : LowRows 6 (traceTable l))
    {d : ℝ} {q : ℝ → ℝ → Fin 4 → ℝ} {z : ℝ} (α : Fin m → ℝ) {β : Fin 2 → ℝ}
    (ht : total α = β 0 + β 1) (hc : Electron.carried l α hm = β 0)
    (h : ∀ i k, ((traceTable l).map fun r => polyAt r.1 d * pairCoeff d (fun _ _ => i * (1 / 2))
      (fun j => carry l j - β 0 * i) r.2 k).sum = q i (β 0 * i) k) :
    loopPart d l (traceTable l) ![] z α = noneDens d q z β := by
  rw [noneDens, Electron.expRest_mul, loopPart, rate_bare l α hm, hc, ht,
    show ∑ i, α i = β 0 + β 1 from ht]
  congr 2
  funext k
  simp only [pairsCoeff, gU_bare l α hm, ht]
  rw [← h]
  congr 1
  refine table_congr hl (fun i j hi hj => ?_) (fun i hi => ?_) k
  · rw [cov_bare l α hm hi hj, ht]
  · rw [mean_bare l α hm hi, hc, ht, div_eq_mul_inv]

theorem table_one : traceTable [bareLeg, bareMass] =
    [([0, 1], []), ([-2, 1], [(0, 1)]), ([-2, 1], [(0, 2)]), ([0, -1], [(1, 2)])] := by
  decide +kernel

theorem table_end : traceTable [bareLeg, bareMass, bareMass] =
    [([0, 1], []), ([-2, 1], [(0, 1)]), ([-2, 1], [(0, 2)]), ([-2, 1], [(0, 3)]),
      ([0, -1], [(1, 2)]), ([0, -1], [(1, 3)]), ([0, -1], [(2, 3)]), ([2, -1], [(0, 1), (2, 3)]),
        ([-2, 1], [(0, 2), (1, 3)]), ([2, -1], [(0, 3), (1, 2)])] := by
  decide +kernel

theorem table_mid : traceTable [bareMass, bareLeg, bareMass] =
    [([0, 1], []), ([0, -1], [(0, 1)]), ([-2, 1], [(0, 2)]), ([-2, 1], [(0, 3)]),
      ([-2, 1], [(1, 2)]), ([-2, 1], [(1, 3)]), ([0, -1], [(2, 3)]), ([0, 1], [(0, 1), (2, 3)]),
        ([4, -1], [(0, 2), (1, 3)]), ([-4, 1], [(0, 3), (1, 2)])] := by
  decide +kernel

theorem carry_eq (l : List (Letter 0)) (v : Fin 4 → ℤ) (i : Fin 4)
    (h : ∀ i : Fin 4, massExt l (Fin.castLE (by norm_num) i) = v i) :
    carry l (Fin.castLE (by norm_num) i) = v i := by
  rw [carry, h]

theorem carry_end (l : List (Letter 0))
    (hl : l = [bareLeg, bareMass] ∨ l = [bareLeg, bareMass, bareMass]) :
    carry l 0 = 1 ∧ carry l 1 = 0 ∧ carry l 2 = 0 ∧ carry l 3 = 0 := by
  have h : ∀ i : Fin 4, massExt l (Fin.castLE (by norm_num) i) = ![1, 0, 0, 0] i := by
    rcases hl with rfl | rfl <;> decide +kernel
  have e := fun i => carry_eq l _ i h
  exact ⟨by simpa using e 0, by simpa using e 1, by simpa using e 2, by simpa using e 3⟩

theorem carry_mid : carry [bareMass, bareLeg, bareMass] 0 = 1 ∧
    carry [bareMass, bareLeg, bareMass] 1 = 1 ∧
    carry [bareMass, bareLeg, bareMass] 2 = 0 ∧ carry [bareMass, bareLeg, bareMass] 3 = 0 := by
  have h : ∀ i : Fin 4, massExt [bareMass, bareLeg, bareMass] (Fin.castLE (by norm_num) i) =
      ![1, 1, 0, 0] i := by
    decide +kernel
  have e := fun i => carry_eq _ _ i h
  exact ⟨by simpa using e 0, by simpa using e 1, by simpa using e 2, by simpa using e 3⟩

theorem dens_one (d z : ℝ) (α : Fin 3 → ℝ) :
    loopPart d [bareLeg, bareMass] (traceTable [bareLeg, bareMass]) ![] z α =
      noneDens d (noneOne d) z ![α 0, α 1 + α 2] := by
  obtain ⟨c0, c1, c2, -⟩ := carry_end _ (.inl rfl)
  refine word_dens (by norm_num) (by decide +kernel) α ?_ ?_ fun i k => ?_
  · change ∑ i : Fin 3, α i = _
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 3, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_three]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 = _
    rw [c0, c1, c2, Matrix.cons_val_zero]
    ring
  · simp only [table_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneOne]
    fin_cases k <;> simp [pairCoeff, polyAt, c0, c1, c2] <;> ring

theorem dens_end (d z : ℝ) (α : Fin 4 → ℝ) :
    loopPart d [bareLeg, bareMass, bareMass] (traceTable [bareLeg, bareMass, bareMass]) ![] z α =
      noneDens d (noneEnd d) z ![α 0, α 1 + (α 2 + α 3)] := by
  obtain ⟨c0, c1, c2, c3⟩ := carry_end _ (.inr rfl)
  refine word_dens (by norm_num) (by decide +kernel) α ?_ ?_ fun i k => ?_
  · change ∑ i : Fin 4, α i = _
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 4, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_four]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 + α 3 * carry _ 3 = _
    rw [c0, c1, c2, c3, Matrix.cons_val_zero]
    ring
  · simp only [table_end, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneEnd]
    fin_cases k <;> simp [pairCoeff, polyAt, linkFree, linkMean, c0, c1, c2, c3] <;> ring

theorem dens_mid (d z : ℝ) (α : Fin 4 → ℝ) :
    loopPart d [bareMass, bareLeg, bareMass] (traceTable [bareMass, bareLeg, bareMass]) ![] z α =
      noneDens d (noneMid d) z ![α 0 + α 1, α 2 + α 3] := by
  obtain ⟨c0, c1, c2, c3⟩ := carry_mid
  refine word_dens (by norm_num) (by decide +kernel) α ?_ ?_ fun i k => ?_
  · change ∑ i : Fin 4, α i = _
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change ∑ i : Fin 4, α i * carry _ (Fin.castLE (by norm_num) i) = _
    rw [Fin.sum_univ_four]
    change α 0 * carry _ 0 + α 1 * carry _ 1 + α 2 * carry _ 2 + α 3 * carry _ 3 = _
    rw [c0, c1, c2, c3, Matrix.cons_val_zero]
    ring
  · simp only [table_mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.cons_val_zero, noneMid]
    fin_cases k <;> simp [pairCoeff, polyAt, linkFree, linkMean, c0, c1, c2, c3] <;> ring

/-! ### The integrals over the total parameter -/

/-- The density with one insertion, with the weight of its merged lines. -/
def turnOne (d z : ℝ) : TurnCoeff where
  p _ := 0
  p' x := d * (1 - x)
  p'' x := d * (d - 4) / 2 * (1 - x)
  r _ := 0
  r' x := z * x * (1 - x) * (d * x - 2 * d - 4 * x + 4)
  u _ := 0

/-- The density with two insertions after the external vertex, with the weight of its lines. -/
def turnEnd (d z : ℝ) : TurnCoeff where
  p x := d * (1 - x) ^ 2
  p' x := -3 * d * (1 - x) ^ 2
  p'' x := -(d * (d ^ 2 - 4) / 4) * (1 - x) ^ 2
  r x := -3 * z * x * (1 - x) ^ 2 * (d + 2 * x - 2)
  r' x := -(d ^ 2 - 4) / 2 * z * x * (2 * x - 1) * (1 - x) ^ 2
  u x := (d - 2) * z ^ 2 * x ^ 3 * (1 - x) ^ 3

/-- The density with the external vertex between the insertions, with the weight of its lines. -/
def turnMid (d z : ℝ) : TurnCoeff where
  p x := d * x * (1 - x)
  p' x := d * (d - 4) * x * (1 - x)
  p'' x := d ^ 2 * (d + 2) / 4 * x * (1 - x)
  r x := z * x * (1 - x) * (2 * d * x ^ 2 - 2 * d * x - d - 8 * x ^ 2 + 8 * x)
  r' x := z * x * (1 - x) * (d ^ 2 * x ^ 2 - d ^ 2 * x + d ^ 2 / 2 + 2 * d * x ^ 2 - 2 * d * x)
  u x := d * z ^ 2 * x ^ 3 * (1 - x) ^ 3

theorem turnOne_cont (d z : ℝ) : (turnOne d z).Cont := by
  constructor <;> simp only [turnOne] <;> fun_prop

theorem turnEnd_cont (d z : ℝ) : (turnEnd d z).Cont := by
  constructor <;> simp only [turnEnd] <;> fun_prop

theorem turnMid_cont (d z : ℝ) : (turnMid d z).Cont := by
  constructor <;> simp only [turnMid] <;> fun_prop

theorem noneDens_turn (d : ℝ) (q : ℝ → ℝ → Fin 4 → ℝ) (z : ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    noneDens d q z ![T * x, T * (1 - x)] = Real.exp (-T) * expRest (T * (x * (1 - x)))
      (fun k => T ^ (1 - d / 2) * T⁻¹ * q T⁻¹ x k) z := by
  have e : T * x + T * (1 - x) = T := by ring
  have h1 : T * x * T⁻¹ = x := by field_simp
  have h2 : T * x - (T * x) ^ 2 / T = T * (x * (1 - x)) := by
    field_simp
  have h3 : T ^ (-d / 2) = T ^ (1 - d / 2) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT]
    congr 1
    ring
  simp only [noneDens, Matrix.cons_val_zero, Matrix.cons_val_one, e, h1, h2, h3,
    Electron.expRest_mul]

theorem rate_turn (z T x : ℝ) : z * (T * (x * (1 - x))) = T * turnRate z x := by
  rw [turnRate]
  ring

section Loops

variable {d z : ℝ} (h4 : d < 4) (hz : 0 ≤ z)

include h4 hz

/-- The loop with one insertion. -/
theorem loop_one : wordInt d 3 [bareLeg, bareMass] ![] z =
    loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d (turnOne d z) z x := by
  obtain ⟨h1, h2⟩ := two_lines h4 (f := fun β => β 1 * noneDens d (noneOne d) z β)
    (turnOne_cont d z) hz fun T hT x hx => by
      simp only [noneDens_turn d _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneOne, rate_turn, turnDens, turnOne, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_one h1]
  simp only [wordInt, dens_one]

/-- The loop with two insertions after the external vertex. -/
theorem loop_end : wordInt d 4 [bareLeg, bareMass, bareMass] ![] z =
    1 / 2 * (loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d (turnEnd d z) z x) := by
  obtain ⟨h1, h2⟩ := two_lines h4 (f := fun β => β 1 * (β 1 * noneDens d (noneEnd d) z β))
    (turnEnd_cont d z) hz fun T hT x hx => by
      simp only [noneDens_turn d _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneEnd, rate_turn, turnDens, turnEnd, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_end h1]
  simp only [wordInt, dens_end]

/-- The loop with the external vertex between the insertions. -/
theorem loop_mid : wordInt d 4 [bareMass, bareLeg, bareMass] ![] z =
    loopGamma d * ∫ x in (0 : ℝ)..1, turnValue d (turnMid d z) z x := by
  obtain ⟨h1, h2⟩ := two_lines h4 (f := fun β => β 0 * (β 1 * noneDens d (noneMid d) z β))
    (turnMid_cont d z) hz fun T hT x hx => by
      simp only [noneDens_turn d _ z hT, Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [expRest, noneMid, rate_turn, turnDens, turnMid, Matrix.cons_val]
      field_simp
      ring
  rw [← h2, ← merge_mid h1]
  simp only [wordInt, dens_mid]

end Loops

/-! ### The remaining integral -/

/-- `1 + z x (1 - x)` is positive. -/
theorem line_pos {z x : ℝ} (hz : 0 < z) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + turnRate z x := by
  have := turnRate_nonneg hz.le hx
  linarith

theorem line_deriv (z x : ℝ) : HasDerivAt (fun x => 1 + turnRate z x) (z * (1 - 2 * x)) x := by
  have h := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).const_mul z).const_add 1
  exact h.congr_deriv (by ring)

theorem interval_value {f g H : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (f x - g x) x)
    (h1 : H 1 = H 0) : ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have i1 : IntervalIntegrable f volume 0 1 := (hu ▸ hf).intervalIntegrable
  have i2 : IntervalIntegrable g volume 0 1 := (hu ▸ hg).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (hu ▸ h) (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, h1, sub_self] at this
  linarith

theorem rate_cont (z : ℝ) : Continuous (turnRate z) := by
  unfold turnRate
  fun_prop

theorem line_cont {z : ℝ} (hz : 0 < z) (r : ℝ) :
    ContinuousOn (fun x => (1 + turnRate z x) ^ r) (Icc 0 1) :=
  (continuous_const.add (rate_cont z)).continuousOn.rpow_const
    fun _ hx => .inl (line_pos hz hx).ne'

theorem turnValue_cont (d : ℝ) {c : TurnCoeff} (hc : c.Cont) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (turnValue d c z) (Icc 0 1) := by
  obtain ⟨p, p', p'', r, r', u⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have ha := rate_cont z
  have w1 := line_cont hz (d / 2 - 4)
  have w2 := line_cont hz (d / 2 - 3)
  have w3 := line_cont hz (d / 2 - 2)
  have key (W₁ W₂ W₃ : ℝ → ℝ) (k₁ : ContinuousOn W₁ (Icc 0 1)) (k₂ : ContinuousOn W₂ (Icc 0 1))
      (k₃ : ContinuousOn W₃ (Icc 0 1)) : ContinuousOn (fun x =>
        p x * ((3 - d / 2) * (W₁ x - 1 + (4 - d / 2) * turnRate z x)) +
          p' x * (W₂ x - 1 + (3 - d / 2) * turnRate z x) +
          p'' x * ((W₃ x - 1) * (2 - d / 2)⁻¹ + turnRate z x) +
          r x * ((3 - d / 2) * (W₁ x - 1)) + r' x * (W₂ x - 1) +
          u x * ((3 - d / 2) * W₁ x)) (Icc 0 1) := by
    fun_prop
  exact key _ _ _ w1 w2 w3

theorem power_steps {b : ℝ} (hb : 0 < b) (d : ℝ) : b ^ (d / 2 - 3) = b ^ (d / 2 - 4) * b ∧
    b ^ (d / 2 - 2) = b ^ (d / 2 - 4) * b ^ 2 := by
  constructor
  · rw [← Real.rpow_add_one hb.ne']
    congr 1
    ring
  · rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb]
    congr 1
    push_cast
    ring

/-- The derivative of a power of `1 + z x (1 - x)` times a polynomial. -/
theorem power_deriv {d z x : ℝ} (hz : 0 < z) (hx : x ∈ Icc (0 : ℝ) 1) {R : ℝ → ℝ} {R' : ℝ}
    (hR : HasDerivAt R R' x) :
    HasDerivAt (fun x => (1 + turnRate z x) ^ (d / 2 - 3) * R x) ((1 + turnRate z x) ^ (d / 2 - 4) *
      ((d / 2 - 3) * (z * (1 - 2 * x)) * R x + (1 + turnRate z x) * R')) x := by
  have hp := line_pos hz hx
  refine (((line_deriv z x).rpow_const (p := d / 2 - 3) (.inl hp.ne')).fun_mul hR).congr_deriv ?_
  rw [show d / 2 - 3 - 1 = d / 2 - 4 by ring, (power_steps hp d).1]
  ring

theorem value_one {d z : ℝ} (h4 : d < 4) (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, turnValue d (turnOne d z) z x = ∫ x in (0 : ℝ)..1, -(2 * (d - 1) * z) *
      (x * (1 - x) * ((1 + turnRate z x) ^ (d / 2 - 3) - 1)) := by
  have hd : d - 4 ≠ 0 := by linarith
  refine interval_value (H := fun x => (1 + turnRate z x) ^ (d / 2 - 3) *
    (2 * (1 + z * x * (1 - x)) * (2 - (d - 4) * (z * x * (1 - x))) / (z * (d - 4))) +
      z * (d - 2) / 2 * (x * (1 - x)) ^ 2) (turnValue_cont d (turnOne_cont d z) hz)
    (continuousOn_const.mul (ContinuousOn.mul (by fun_prop)
      ((line_cont hz _).sub continuousOn_const))) (fun x hx => ?_) (by simp [turnRate])
  have hp := line_pos hz hx
  have a1 : HasDerivAt (fun x => z * x * (1 - x)) (z * (1 - 2 * x)) x :=
    (((hasDerivAt_id' x).const_mul z).fun_mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv
      (by ring)
  have a2 : HasDerivAt (fun x => x * (1 - x)) (1 - 2 * x) x :=
    ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
  have hR := (((a1.const_add 1).const_mul 2).fun_mul
    ((a1.const_mul (d - 4)).const_sub 2)).div_const (z * (d - 4))
  refine ((power_deriv (d := d) hz hx hR).fun_add
    ((a2.fun_pow 2).const_mul (z * (d - 2) / 2))).congr_deriv ?_
  obtain ⟨e3, e2⟩ := power_steps hp d
  have hv : 2 - d / 2 = -(d - 4) / 2 := by ring
  simp only [turnValue, turnOne, e3, e2, hv]
  generalize (1 + turnRate z x) ^ (d / 2 - 4) = w
  unfold turnRate
  field_simp
  push_cast
  ring

theorem value_two {d z : ℝ} (h4 : d < 4) (hz : 0 < z) :
    ∫ x in (0 : ℝ)..1, (turnValue d (turnEnd d z) z x + turnValue d (turnMid d z) z x) =
      ∫ x in (0 : ℝ)..1, -(4 * (d - 1) * z) * (x * (1 - x) *
        ((3 - d / 2) * (1 + turnRate z x) ^ (d / 2 - 4) -
          1 / 2 * (1 + turnRate z x) ^ (d / 2 - 3) - (5 - d) / 2)) := by
  have hd : d - 4 ≠ 0 := by linarith
  refine interval_value (H := fun x => (1 + turnRate z x) ^ (d / 2 - 3) *
    (-(4 * d - 4 + ((-2 * d ^ 2 + 2 * d) * x ^ 3 +
        (6 * d ^ 2 - 18 * d + 12) * x ^ 2 +
        (-4 * d ^ 2 + 16 * d - 12) * x ^ 1) * z + ((4 * d ^ 2 - 12 * d + 8) * x ^ 5 +
        (-11 * d ^ 2 + 30 * d - 16) * x ^ 4 +
        (10 * d ^ 2 - 24 * d + 8) * x ^ 3 +
        (-3 * d ^ 2 + 6 * d) * x ^ 2) * z ^ 2) / (z * (d - 4))) +
      (((-4 * d ^ 2 + 4 * d) * x ^ 3 +
        (8 * d ^ 2 - 8 * d) * x ^ 2 +
        (-4 * d ^ 2 + 4 * d) * x ^ 1) + ((2 * d ^ 3 - 6 * d ^ 2 - 12 * d + 16) * x ^ 5 +
        (-7 * d ^ 3 + 31 * d ^ 2 - 10 * d - 8) * x ^ 4 +
        (8 * d ^ 3 - 44 * d ^ 2 + 56 * d - 32) * x ^ 3 +
        (-3 * d ^ 3 + 19 * d ^ 2 - 34 * d + 24) * x ^ 2) * z) / (2 * (d - 4)))
    ((turnValue_cont d (turnEnd_cont d z) hz).add (turnValue_cont d (turnMid_cont d z) hz))
    (continuousOn_const.mul (ContinuousOn.mul (by fun_prop)
      (((continuousOn_const.mul (line_cont hz _)).sub (continuousOn_const.mul (line_cont hz _))).sub
        continuousOn_const))) (fun x hx => ?_) (by simp [turnRate]; try ring)
  have hp := line_pos hz hx
  have pw (n : ℕ) (c : ℝ) := (hasDerivAt_pow n x).const_mul c
  have r1 := ((pw 3 (-2 * d ^ 2 + 2 * d)).fun_add (pw 2 (6 * d ^ 2 - 18 * d + 12))).fun_add
      (pw 1 (-4 * d ^ 2 + 16 * d - 12))
  have r2 := (((pw 5 (4 * d ^ 2 - 12 * d + 8)).fun_add (pw 4 (-11 * d ^ 2 + 30 * d - 16))).fun_add
      (pw 3 (10 * d ^ 2 - 24 * d + 8))).fun_add (pw 2 (-3 * d ^ 2 + 6 * d))
  have s0 := ((pw 3 (-4 * d ^ 2 + 4 * d)).fun_add (pw 2 (8 * d ^ 2 - 8 * d))).fun_add
      (pw 1 (-4 * d ^ 2 + 4 * d))
  have s1 := (((pw 5 (2 * d ^ 3 - 6 * d ^ 2 - 12 * d + 16)).fun_add
      (pw 4 (-7 * d ^ 3 + 31 * d ^ 2 - 10 * d - 8))).fun_add (pw 3
          (8 * d ^ 3 - 44 * d ^ 2 + 56 * d - 32))).fun_add (pw 2
              (-3 * d ^ 3 + 19 * d ^ 2 - 34 * d + 24))
  have hR := ((((r1.mul_const z).const_add (4 * d - 4)).fun_add
      (r2.mul_const (z ^ 2))).fun_neg).div_const
    (z * (d - 4))
  refine ((power_deriv (d := d) hz hx hR).fun_add
    ((s0.fun_add (s1.mul_const z)).div_const (2 * (d - 4)))).congr_deriv ?_
  obtain ⟨e3, e2⟩ := power_steps hp d
  have hv : 2 - d / 2 = -(d - 4) / 2 := by ring
  simp only [turnValue, turnEnd, turnMid, e3, e2, hv]
  generalize (1 + turnRate z x) ^ (d / 2 - 4) = w
  unfold turnRate
  field_simp
  push_cast
  ring

/-- **The loop with one mass insertion.** -/
theorem mass_insert {d s : ℝ} (h4 : d < 4) (hs : 0 < s) :
    wordInt d 3 [bareLeg, bareMass] ![] s / s = -(3 / 2) * (loopGamma d * insertOne d s) := by
  rw [loop_one h4 hs.le, value_one h4 hs, insertOne, intervalIntegral.integral_const_mul]
  have e : ∫ x in (0 : ℝ)..1, x * (1 - x) * ((1 + x * (1 - x) * s) ^ (d / 2 - 3) - 1) =
      ∫ x in (0 : ℝ)..1, x * (1 - x) * ((1 + turnRate s x) ^ (d / 2 - 3) - 1) :=
    intervalIntegral.integral_congr fun x _ => by simp only [turnRate, mul_comm s]
  rw [e]
  generalize ∫ x in (0 : ℝ)..1, x * (1 - x) * ((1 + turnRate s x) ^ (d / 2 - 3) - 1) = A
  field_simp
  ring

/-- **The loops with two mass insertions.** -/
theorem double_insert {d s : ℝ} (h4 : d < 4) (hs : 0 < s) :
    (2 * wordInt d 4 [bareLeg, bareMass, bareMass] ![] s +
      wordInt d 4 [bareMass, bareLeg, bareMass] ![] s) / s =
        3 * (loopGamma d * insertTwo d s) := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := value_two h4 hs
  rw [intervalIntegral.integral_add
    (hu ▸ turnValue_cont d (turnEnd_cont d s) hs).intervalIntegrable
    (hu ▸ turnValue_cont d (turnMid_cont d s) hs).intervalIntegrable,
    intervalIntegral.integral_const_mul] at h
  have e : ∫ x in (0 : ℝ)..1, x * (1 - x) * ((3 - d / 2) * (1 + x * (1 - x) * s) ^ (d / 2 - 4) -
      1 / 2 * (1 + x * (1 - x) * s) ^ (d / 2 - 3) - (5 - d) / 2) =
      ∫ x in (0 : ℝ)..1, x * (1 - x) * ((3 - d / 2) * (1 + turnRate s x) ^ (d / 2 - 4) -
        1 / 2 * (1 + turnRate s x) ^ (d / 2 - 3) - (5 - d) / 2) :=
    intervalIntegral.integral_congr fun x _ => by simp only [turnRate, mul_comm s]
  rw [loop_end h4 hs.le, loop_mid h4 hs.le, insertTwo, e, div_eq_iff hs.ne']
  linear_combination loopGamma d * h

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
