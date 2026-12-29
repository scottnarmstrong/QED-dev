/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.LineCentre

/-!
# Bounds of the integrand by circuits

A circuit is a set of lines whose combination is a given form. The factor of a circuit is a power of
the sum of `1 / x i` over its lines.

* `one_le_schur_mul_circ`: a lower bound of the exponent `schur`;
* `abs_numerator_le`: **the numerator near the mass shell**;
* `abs_center_mul_le`: **the numerator far from the mass shell**.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

variable {m : ℕ}

/-- The sum of `1 / x i` over the lines of the mask `s`; `f i` is the number of the line `i`. -/
def invSum {N : ℕ} (f : Fin m ↪ Fin N) (s : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, if s.testBit (f i) = true then (x i)⁻¹ else 0

/-- The product of the powers of these sums over the circuits of a certificate. -/
def circ {N : ℕ} (f : Fin m ↪ Fin N) (den : ℕ) (cs : List (ℕ × ℕ)) (x : Fin m → ℝ) : ℝ :=
  (cs.map fun e => invSum f e.2 x ^ ((e.1 : ℝ) / den)).prod

/-- The combination `c` of the lines `u` is the form `w`, up to the multiple `a` of the external
momentum, and only lines of the mask `s` occur. -/
def IsCirc {L m N : ℕ} (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N) (w : Fin (L + 1) → ℝ)
    (a : ℝ) (s : ℕ) : Prop :=
  ∃ c : Fin m → ℝ, (∀ j, w j = ∑ i, c i * u i j + if j = Fin.last L then a else 0) ∧
    ∀ i, c i ≠ 0 → s.testBit (f i) = true

/-- The sum of the weights of a list of circuits. -/
def wt (cs : List (ℕ × ℕ)) : ℕ := (cs.map Prod.fst).sum

/-- The bilinear form of the numerator at the centre. -/
def BB {L m : ℕ} (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) (v w : Fin (L + 1) → ℝ) : ℝ :=
  centerVal (lineQ u x) v * centerVal (lineQ u x) w

variable {L m N : ℕ}

variable {L m N : ℕ}

/-- The external offset disappears when taking the loop part. -/
private theorem loopVec_eq_sum {u : Fin m → Fin (L + 1) → ℝ} {c : Fin m → ℝ}
    {w : Fin (L + 1) → ℝ} {a : ℝ}
    (hw : ∀ j, w j = ∑ i, c i * u i j + if j = Fin.last L then a else 0) :
    QED.DimReg.loopVec w = ∑ i, c i • QED.DimReg.loopVec (u i) := by
  funext j
  simpa [QED.DimReg.loopVec, (Fin.castSucc_lt_last j).ne, Finset.sum_apply] using hw j.castSucc

/-- Positive line parameters make the Schur complement nonnegative. -/
private theorem line_schur_nonneg {u : Fin m → Fin (L + 1) → ℝ} {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (hp : (loopBlock (lineQ u x)).PosDef) :
    0 ≤ schur (lineQ u x) := by
  rw [schur_eq_sum_center_sq u x hp.det_pos.ne']
  exact sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)

/-- The external diagonal entry of the line form is the mass sum. -/
private theorem lineQ_last (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) :
    lineQ u x (Fin.last L) (Fin.last L) = mass u x := by
  simp only [lineQ, mass, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, sq]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The inverse-parameter sum over a mask is nonnegative. -/
theorem invSum_nonneg (f : Fin m ↪ Fin N) (s : ℕ) {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) : 0 ≤ invSum f s x := by
  exact sum_nonneg fun i _ => by
    split <;> first | exact inv_nonneg.mpr (hx i).le | exact le_rfl

/-- The circuit product is nonnegative, including for an empty list. -/
private theorem circ_nonneg (f : Fin m ↪ Fin N) (den : ℕ) (cs : List (ℕ × ℕ))
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) : 0 ≤ circ f den cs x := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
  exact Real.rpow_nonneg (invSum_nonneg f e.2 hx) _

/-- Appending circuit lists multiplies their bounds. -/
private theorem circ_append (f : Fin m ↪ Fin N) (den : ℕ) (cs ds : List (ℕ × ℕ))
    (x : Fin m → ℝ) : circ f den (cs ++ ds) x = circ f den cs x * circ f den ds x := by
  simp [circ]

/-- The total squared coefficient bounds every coefficient supported on the mask. -/
private theorem coeff_bound (f : Fin m ↪ Fin N) (s : ℕ) (c : Fin m → ℝ)
    (hc : ∀ i, c i ≠ 0 → s.testBit (f i) = true) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    (∑ i, c i ^ 2 / x i) ≤ (∑ i, c i ^ 2) * invSum f s x := by
  rw [invSum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases hb : s.testBit (f i) = true
  · rw [ite_eq_left hb, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (fun j _ => sq_nonneg (c j)) hi) (inv_nonneg.mpr (hx i).le)
  · have hc0 : c i = 0 := by
      by_contra hn
      exact hb (hc i hn)
    simp [hb, hc0]

/-- Multiplying the powered circuit bounds adds their exponents. -/
private theorem weighted_circuit_bound (f : Fin m ↪ Fin N) (den : ℕ) (cs : List (ℕ × ℕ))
    (P : (Fin m → ℝ) → Prop) (z r : (Fin m → ℝ) → ℝ)
    (hz : ∀ x, (∀ i, 0 < x i) → P x → 0 ≤ z x)
    (hr : ∀ x, (∀ i, 0 < x i) → P x → 0 ≤ r x)
    (hb : ∀ e ∈ cs, ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (∀ i, 0 < x i) → P x →
      z x ≤ A * (r x * invSum f e.2 x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∀ i, 0 < x i) → P x →
      z x ^ ((wt cs : ℝ) / den) ≤ K * (r x ^ ((wt cs : ℝ) / den) * circ f den cs x) := by
  induction cs with
  | nil =>
      exact ⟨1, zero_le_one, fun x _ _ => by simp [wt, circ]⟩
  | cons e es ih =>
      obtain ⟨A, hA, he⟩ := hb e (by simp)
      obtain ⟨K, hK, hes⟩ := ih fun d hd => hb d (List.mem_cons_of_mem _ hd)
      let t : ℝ := (e.1 : ℝ) / den
      let s : ℝ := (wt es : ℝ) / den
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hs : 0 ≤ s := by dsimp [s]; positivity
      have hexp : (wt (e :: es) : ℝ) / den = t + s := by
        change ((e.1 + wt es : ℕ) : ℝ) / den = t + s
        rw [Nat.cast_add, add_div]
      refine ⟨A ^ t * K, mul_nonneg (Real.rpow_nonneg hA _) hK, ?_⟩
      intro x hx hp
      have hz0 := hz x hx hp
      have hr0 := hr x hx hp
      have hinv := invSum_nonneg f e.2 hx
      have he' : z x ^ t ≤ A ^ t * (r x ^ t * invSum f e.2 x ^ t) := by
        simpa only [Real.mul_rpow hA (mul_nonneg hr0 hinv), Real.mul_rpow hr0 hinv] using
          Real.rpow_le_rpow hz0 (he x hx hp) ht
      rw [hexp, Real.rpow_add_of_nonneg hz0 ht hs, Real.rpow_add_of_nonneg hr0 ht hs]
      calc
        _ ≤ (A ^ t * (r x ^ t * invSum f e.2 x ^ t)) * (K * (r x ^ s * circ f den es x)) :=
          mul_le_mul he' (hes x hx hp) (Real.rpow_nonneg hz0 _)
            (mul_nonneg (Real.rpow_nonneg hA _)
              (mul_nonneg (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg hinv _)))
        _ = _ := by
          change _ = (A ^ t * K) * ((r x ^ t * r x ^ s) *
            (invSum f e.2 x ^ t * circ f den es x))
          ring

/-- A list of half the denominator weight gives a square root. -/
private theorem half_weight {den : ℕ} {cs : List (ℕ × ℕ)}
    (hden : 0 < den) (hwt : 2 * wt cs = den) : (wt cs : ℝ) / den = 1 / 2 := by
  have hden' : 0 < (den : ℝ) := by exact_mod_cast hden
  have hwt' : 2 * (wt cs : ℝ) = (den : ℝ) := by exact_mod_cast hwt
  apply (div_eq_iff hden'.ne').2
  linarith

/-- A masked circuit bounds the squared centre value after its offset is removed. -/
private theorem center_circuit {u : Fin m → Fin (L + 1) → ℝ} {f : Fin m ↪ Fin N}
    {w : Fin (L + 1) → ℝ} {a : ℝ} {s : ℕ} (h : IsCirc u f w a s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      (centerVal (lineQ u x) w - a) ^ 2 ≤ A * (schur (lineQ u x) * invSum f s x) := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨∑ i, c i ^ 2, sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  intro x hx hp
  obtain ⟨hR, hsq⟩ := centerVal_sub_sq_le L m u x c w a hx hp hc
  calc
    _ ≤ schur (lineQ u x) * ∑ i, c i ^ 2 / x i := hsq
    _ ≤ schur (lineQ u x) * ((∑ i, c i ^ 2) * invSum f s x) :=
      mul_le_mul_of_nonneg_left (coeff_bound f s c hs hx) hR
    _ = _ := by ring

/-- A circuit for the external momentum bounds the reciprocal of the Schur complement. -/
private theorem external_circuit {u : Fin m → Fin (L + 1) → ℝ} {f : Fin m ↪ Fin N} {s : ℕ}
    (h : IsCirc u f 0 (-1) s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      1 ≤ A * (schur (lineQ u x) * invSum f s x) := by
  obtain ⟨A, hA, hb⟩ := center_circuit h
  refine ⟨A, hA, fun x hx hp => ?_⟩
  have hzero : centerVal (lineQ u x) 0 = 0 :=
    (centerVal_of_loopVec_eq_zero (Q := lineQ u x) (w := 0) rfl).1
  simpa only [hzero, zero_sub, neg_neg, one_pow] using hb x hx hp

/-- Lower bound of `schur` by circuits with the external momentum. -/
theorem one_le_schur_mul_circ :
  ∀ (L m N : ℕ) (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N) (den : ℕ)
    (cs : List (ℕ × ℕ)), 0 < den → (∀ e ∈ cs, IsCirc u f 0 (-1) e.2) →
    ∃ K, ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      (loopBlock (lineQ u x)).PosDef →
      1 ≤ K * schur (lineQ u x) ^ ((wt cs : ℝ) / den) * circ f den cs x := by
  intro L m N u f den cs _ hc
  obtain ⟨K, _, hK⟩ := weighted_circuit_bound f den cs
    (fun x => (loopBlock (lineQ u x)).PosDef) (fun _ => 1) (fun x => schur (lineQ u x))
    (fun _ _ _ => zero_le_one) (fun _ hx hp => line_schur_nonneg hx hp)
    (fun e he => external_circuit (hc e he))
  refine ⟨K, fun x hx hp => ?_⟩
  simpa only [Real.one_rpow, mul_assoc] using hK x hx hp

/-- A circuit bounds the self-pairing using its loop coefficients. -/
private theorem loop_circuit {u : Fin m → Fin (L + 1) → ℝ} {f : Fin m ↪ Fin N}
    {w : Fin (L + 1) → ℝ} {a : ℝ} {s : ℕ} (h : IsCirc u f w a s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      loopPair (lineQ u x) w w ≤ A * (1 * invSum f s x) := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨∑ i, c i ^ 2, sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  intro x hx hp
  rw [one_mul]
  exact (loopPair_self_le_of_comb hx hp.det_pos.ne' (loopVec_eq_sum hc)).trans
    (coeff_bound f s c hs hx)

/-- Circuits of total weight one half bound the square root of the self-pairing. -/
private theorem sqrt_loop_le_circ (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N)
    (den : ℕ) (cs : List (ℕ × ℕ)) (w : Fin (L + 1) → ℝ) (hden : 0 < den)
    (hwt : 2 * wt cs = den) (hc : ∀ e ∈ cs, ∃ a, IsCirc u f w a e.2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      √(loopPair (lineQ u x) w w) ≤ K * circ f den cs x := by
  obtain ⟨K, hK, h⟩ := weighted_circuit_bound f den cs
    (fun x => (loopBlock (lineQ u x)).PosDef) (fun x => loopPair (lineQ u x) w w)
    (fun _ => 1) (fun _ _ hp => loopPair_self_nonneg hp w) (fun _ _ _ => zero_le_one)
    (fun e he => by
      obtain ⟨a, ha⟩ := hc e he
      exact loop_circuit ha)
  refine ⟨K, hK, fun x hx hp => ?_⟩
  simpa only [half_weight hden hwt, ← Real.sqrt_eq_rpow, Real.sqrt_one, one_mul] using h x hx hp

/-- With zero external components, the centre product is bounded by the mass gap times the norms. -/
private theorem abs_BB_le_mass_gap (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ)
    (v w : Fin (L + 1) → ℝ) (hp : (loopBlock (lineQ u x)).PosDef)
    (hv : v (Fin.last L) = 0) (hw : w (Fin.last L) = 0)
    (hgap : 0 ≤ mass u x - schur (lineQ u x)) :
    |BB u x v w| ≤ (√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) *
      (mass u x - schur (lineQ u x)) := by
  let Q := lineQ u x
  let g := mass u x - schur Q
  have hQ : Q.IsSymm := isSymm_sum_vecMulVec u x
  have hv' := abs_centerVal_le hQ hp hv
  have hw' := abs_centerVal_le hQ hp hw
  rw [show Q (Fin.last L) (Fin.last L) = mass u x from lineQ_last u x] at hv' hw'
  change |centerVal Q v * centerVal Q w| ≤ (√(loopPair Q v v) * √(loopPair Q w w)) * g
  rw [abs_mul]
  calc
    _ ≤ (√(loopPair Q v v) * √g) * (√(loopPair Q w w) * √g) :=
      mul_le_mul hv' hw' (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (√(loopPair Q v v) * √(loopPair Q w w)) * (√g) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hgap]

/-- The numerator near the mass shell. The weights of the circuits for `v` and for `w` have
the sum `1 / 2`; their combinations agree with the forms up to the external momentum. -/
theorem abs_numerator_le :
  ∀ (L m N : ℕ) (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N) (den : ℕ)
    (cv cw : List (ℕ × ℕ)) (v w : Fin (L + 1) → ℝ), 0 < den → 2 * wt cv = den → 2 * wt cw = den →
    v (Fin.last L) = 0 → w (Fin.last L) = 0 →
    (∀ e ∈ cv, ∃ a, IsCirc u f v a e.2) → (∀ e ∈ cw, ∃ a, IsCirc u f w a e.2) →
    ∃ K, ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      let Q := lineQ u x
      |loopPair Q v w| ≤ K * circ f den (cv ++ cw) x ∧
      (0 ≤ mass u x - schur Q → |BB u x v w| ≤
        K * (mass u x - schur Q) * circ f den (cv ++ cw) x) := by
  intro L m N u f den cv cw v w hden hwtv hwtw hv hw hcv hcw
  obtain ⟨Kv, hKv, hvb⟩ := sqrt_loop_le_circ u f den cv v hden hwtv hcv
  obtain ⟨Kw, _, hwb⟩ := sqrt_loop_le_circ u f den cw w hden hwtw hcw
  refine ⟨Kv * Kw, fun x hx hp => ?_⟩
  dsimp only
  let Q := lineQ u x
  have hprod : √(loopPair Q v v) * √(loopPair Q w w) ≤
      (Kv * Kw) * circ f den (cv ++ cw) x := by
    calc
      _ ≤ (Kv * circ f den cv x) * (Kw * circ f den cw x) :=
        mul_le_mul (hvb x hx hp) (hwb x hx hp) (Real.sqrt_nonneg _)
          (mul_nonneg hKv (circ_nonneg f den cv hx))
      _ = _ := by rw [circ_append]; ring
  refine ⟨(abs_loopPair_le (isSymm_sum_vecMulVec u x) hp v w).trans hprod, ?_⟩
  intro hgap
  calc
    _ ≤ (√(loopPair Q v v) * √(loopPair Q w w)) * (mass u x - schur Q) :=
      abs_BB_le_mass_gap u x v w hp hv hw hgap
    _ ≤ ((Kv * Kw) * circ f den (cv ++ cw) x) * (mass u x - schur Q) :=
      mul_le_mul_of_nonneg_right hprod hgap
    _ = _ := by ring

/-- Circuits of total weight one half bound the absolute shifted centre value. -/
private theorem abs_center_sub_le_circ (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N)
    (den : ℕ) (cs : List (ℕ × ℕ)) (w : Fin (L + 1) → ℝ) (a : ℝ) (hden : 0 < den)
    (hwt : 2 * wt cs = den) (hc : ∀ e ∈ cs, IsCirc u f w a e.2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      |centerVal (lineQ u x) w - a| ≤ K * (√(schur (lineQ u x)) * circ f den cs x) := by
  obtain ⟨K, hK, h⟩ := weighted_circuit_bound f den cs
    (fun x => (loopBlock (lineQ u x)).PosDef) (fun x => (centerVal (lineQ u x) w - a) ^ 2)
    (fun x => schur (lineQ u x)) (fun _ _ _ => sq_nonneg _) (fun _ hx hp => line_schur_nonneg hx hp)
    (fun e he => center_circuit (hc e he))
  refine ⟨K, hK, fun x hx hp => ?_⟩
  simpa only [half_weight hden hwt, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs] using h x hx hp

/-- The triangle inequality restores an offset with one uniform multiplier. -/
private theorem abs_le_of_abs_sub_le {c a K z : ℝ} (hK : 0 ≤ K) (hz : 0 ≤ z)
    (h : |c - a| ≤ K * z) : |c| ≤ (1 + K) * (|a| + z) := by
  calc
    |c| = |(c - a) + a| := by rw [sub_add_cancel]
    _ ≤ |c - a| + |a| := abs_add_le _ _
    _ ≤ K * z + |a| := add_le_add h le_rfl
    _ ≤ _ := by nlinarith only [hz, mul_nonneg hK (abs_nonneg a)]

/-- The numerator far from the mass shell. The combinations are the forms themselves, up to
the multiples `a`, `b` of the external momentum, which are `0` for exact ones. -/
theorem abs_center_mul_le :
  ∀ (L m N : ℕ) (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N) (den : ℕ)
    (cv cw : List (ℕ × ℕ)) (v w : Fin (L + 1) → ℝ) (a b : ℝ), 0 < den → 2 * wt cv = den →
    2 * wt cw = den → (∀ e ∈ cv, IsCirc u f v a e.2) → (∀ e ∈ cw, IsCirc u f w b e.2) →
    ∃ K, ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      let R := schur (lineQ u x)
      |BB u x v w| ≤ K * (|a * b| + |a| * √R * circ f den cw x +
        |b| * √R * circ f den cv x + R * circ f den (cv ++ cw) x)
 := by
  intro L m N u f den cv cw v w a b hden hwtv hwtw hcv hcw
  obtain ⟨Kv, hKv, hv⟩ := abs_center_sub_le_circ u f den cv v a hden hwtv hcv
  obtain ⟨Kw, hKw, hw⟩ := abs_center_sub_le_circ u f den cw w b hden hwtw hcw
  refine ⟨(1 + Kv) * (1 + Kw), fun x hx hp => ?_⟩
  dsimp only
  let R := schur (lineQ u x)
  let V := circ f den cv x
  let W := circ f den cw x
  have hv0 : 0 ≤ √R * V := mul_nonneg (Real.sqrt_nonneg _) (circ_nonneg f den cv hx)
  have hw0 : 0 ≤ √R * W := mul_nonneg (Real.sqrt_nonneg _) (circ_nonneg f den cw hx)
  have hv' := abs_le_of_abs_sub_le hKv hv0 (hv x hx hp)
  have hw' := abs_le_of_abs_sub_le hKw hw0 (hw x hx hp)
  rw [BB, abs_mul, abs_mul a b, circ_append]
  calc
    _ ≤ ((1 + Kv) * (|a| + √R * V)) * ((1 + Kw) * (|b| + √R * W)) :=
      mul_le_mul hv' hw' (abs_nonneg _)
        (mul_nonneg (add_nonneg zero_le_one hKv) (add_nonneg (abs_nonneg _) hv0))
    _ = ((1 + Kv) * (1 + Kw)) *
        (|a| * |b| + |a| * √R * W + |b| * √R * V + (√R) ^ 2 * (V * W)) := by ring
    _ = _ := by rw [Real.sq_sqrt (line_schur_nonneg hx hp)]

end

end QED.FourLoop.Ends

end
