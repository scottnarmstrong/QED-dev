/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.BridgeNode

/-!
# The two classes of the two-loop density at fixed weights of the electron lines

Notation: `a` is the total weight of the electron lines that carry the photon momentum, `d` the
total weight of the lines that carry the external momentum, `w` the weight of the line that carries
both, and `X = w - a d`. For the self-energy class `w = 0`.

`nodeA` and `nodeB` show that the integrands of the two classes, in the second normalization of
the outer simplex, have the form `NodeAt`, with elementary functions of the root.
-/

@[expose] public section

open MeasureTheory Set QED.ChainProof.SetAKS

namespace QED.FourLoop.DressedLoop.Bridge

noncomputable section

/-! ### The coefficients of the root -/

/-- The constant term of the denominator. -/
def coefN (d s : ℝ) : ℝ := 1 + d * (1 - d) * s

theorem admissible {a d X s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s)
    (hX : X ^ 2 ≤ d * (1 - d) * (a * (1 - a))) :
    Admissible (coefN d s) (a * (1 - a)) (s * X ^ 2) where
  pos := mul_pos ha.1 (by linarith [ha.2])
  nonneg := by positivity
  le := by
    have := mul_le_mul_of_nonneg_left hX hs
    unfold coefN
    linarith

/-- `q ≤ C` implies `q / g ≤ C` when `g ≥ 1`. -/
theorem div_gap_le {N G Y L : ℝ} (h : Admissible N G Y) (hL : 0 ≤ L) :
    root N G Y L / gap N G Y L ≤ root N G Y L :=
  div_le_self (h.root_nonneg hL) (h.gap_ge hL)

/-! ### The self-energy class -/

/-- The integrand of the self-energy class. -/
def classA (s u : ℝ) (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  r⁻¹ * ((1 - r) * ksDGA 1 u r s ![1 - p.1 - p.2, p.2, (1 - r) * p.1])

/-- The root for the self-energy class. -/
def rootA (s : ℝ) (p : ℝ × ℝ) (L : ℝ) : ℝ :=
  root (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) L

/-- The gap for the self-energy class. -/
def gapA (s : ℝ) (p : ℝ × ℝ) (L : ℝ) : ℝ :=
  gap (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) L

/-- The numerator of the double pole of the self-energy class at the root `q`. -/
def numerA (s a d q : ℝ) : ℝ :=
  16 * d * (1 - d * (1 + a ^ 2 * q)) * (4 * a * q + (1 - a * (1 - a) * q) *
    (3 + (d * (1 + a ^ 2 * q)) ^ 2 * s))

/-- The part with a double pole of the self-energy class. -/
def poleA (s : ℝ) (p : ℝ × ℝ) (L : ℝ) : ℝ :=
  (1 - p.1 - p.2) * numerA s p.1 p.2 (rootA s p L) * rootA s p L / gapA s p L

/-- The part with a simple pole of the self-energy class, as a function of the root. -/
def slopeA (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  -16 * (1 - p.1 - p.2) * (1 - p.1 * (1 - p.1) * y) * (p.2 * (1 + p.1 ^ 2 * y)) *
    (4 * (p.2 * (1 + p.1 ^ 2 * y)) - 3)

/-- The primitive of `slopeA`. -/
def primA (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  -16 * (1 - p.1 - p.2) * p.2 * ((4 * p.2 - 3) * y +
    ((8 * p.2 - 3) * p.1 ^ 2 - (4 * p.2 - 3) * (p.1 * (1 - p.1))) * y ^ 2 / 2 +
    (4 * p.2 * p.1 ^ 4 - (8 * p.2 - 3) * p.1 ^ 2 * (p.1 * (1 - p.1))) * y ^ 3 / 3 -
    4 * p.2 * p.1 ^ 4 * (p.1 * (1 - p.1)) * y ^ 4 / 4)

/-- The identity of the self-energy class at the root. -/
theorem classA_eq {a d s u L q g : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hg : 0 < g)
    (hG : a * (1 - a) * q < 1) (hu : 0 < u) (hL : 0 < L)
    (e : s * (a * d) ^ 2 * q ^ 2 - (coefN d s + a * (1 - a) * L) * q + L = 0) :
    a * (1 - a * (1 - a) * q) / ((1 + a ^ 2 * q) ^ 2 * g) *
        classA s u (a, d) (a * q / (1 + a ^ 2 * q)) =
      (1 - a - d) * numerA s a d q * q / g / (L + u) ^ 2 +
        slopeA (a, d) q * ((1 - a * (1 - a) * q) / g) / (L + u) := by
  have ha0 := ha.1
  have h1 : 0 < 1 + a ^ 2 * q := by positivity
  have h2 : 0 < 1 - a * (1 - a) * q := by linarith
  have h3 : 0 < L + u := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = a * q / (1 + a ^ 2 * q) := ⟨_, rfl⟩
  have e1 : 1 - r = (1 - a * (1 - a) * q) / (1 + a ^ 2 * q) := by
    rw [hr, eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have eS : 1 - a - d + d + (1 - r) * a = 1 / (1 + a ^ 2 * q) := by
    rw [e1, eq_div_iff h1.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ h1.ne']
    ring
  have eσ : d / (1 / (1 + a ^ 2 * q)) = d * (1 + a ^ 2 * q) := by rw [div_div_eq_mul_div, div_one]
  have eD : d * (1 - a - d + (1 - r) * a) * s / (1 / (1 + a ^ 2 * q)) + (1 - a - d + d) * 1 ^ 2 +
      (1 - r) * a * (1 ^ 2 / (1 - r) + u / r) =
      (1 - a * (1 - a) * q) / q * (L + u) := by
    have h4 : (1 - r) * a * (1 ^ 2 / (1 - r) + u / r) =
        a + (1 - a * (1 - a) * q) / q * u := by
      have h5 : 1 - r ≠ 0 := by rw [e1]; positivity
      have h6 : (1 - r) * a / r = (1 - a * (1 - a) * q) / q := by
        rw [e1, hr]
        field_simp
      rw [mul_add, mul_div_assoc', mul_div_assoc', ← h6]
      field_simp
    have h7 : 1 - a - d + (1 - r) * a = 1 / (1 + a ^ 2 * q) - d := by linarith
    rw [h4, h7]
    have h8 : d * (1 / (1 + a ^ 2 * q) - d) * s / (1 / (1 + a ^ 2 * q)) =
        d * (1 - d * (1 + a ^ 2 * q)) * s := by
      field_simp
    rw [h8, mul_add]
    unfold coefN at e
    rw [← sub_eq_zero]
    field_simp
    linear_combination -e
  have h9 : 0 < (1 - a * (1 - a) * q) / q * (L + u) := by positivity
  simp only [classA, ksDGA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← hr, eS, eD, eσ, e1, hr]
  unfold numerA slopeA
  field_simp
  ring

theorem hasDerivAt_primA (p : ℝ × ℝ) (y : ℝ) : HasDerivAt (primA p) (slopeA p y) y := by
  have h1 : ∀ n : ℕ, HasDerivAt (fun y : ℝ => y ^ (n + 1)) ((n + 1 : ℕ) * y ^ n) y := fun n => by
    simpa using hasDerivAt_pow (n + 1) y
  have h0 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
  refine (((((h0.const_mul (4 * p.2 - 3)).fun_add
    (((h1 1).const_mul ((8 * p.2 - 3) * p.1 ^ 2 - (4 * p.2 - 3) * (p.1 * (1 - p.1)))).div_const
      2)).fun_add (((h1 2).const_mul (4 * p.2 * p.1 ^ 4 - (8 * p.2 - 3) * p.1 ^ 2 *
        (p.1 * (1 - p.1)))).div_const 3)).fun_sub
    (((h1 3).const_mul (4 * p.2 * p.1 ^ 4 * (p.1 * (1 - p.1)))).div_const 4)).const_mul
      (-16 * (1 - p.1 - p.2) * p.2)).congr_deriv ?_
  unfold slopeA
  push_cast
  ring

/-- The shifted fraction of the self-energy class lies in `[0, 1]`. -/
theorem fraction_mem {a d y : ℝ} (h : (a, d) ∈ ksUTri) (hy : 0 ≤ y) (hG : a * (1 - a) * y ≤ 1) :
    0 ≤ d * (1 + a ^ 2 * y) ∧ d * (1 + a ^ 2 * y) ≤ 1 ∧ a * y * d ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have ha : 0 < 1 - a := by linarith
  have h4 : a * y * (1 - a) ≤ 1 := by nlinarith
  have h5 : a * y * d ≤ a * y * (1 - a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨by positivity, ?_, h5.trans h4⟩
  have h6 : d * (1 + a ^ 2 * y) ≤ (1 - a) * (1 + a ^ 2 * y) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h7 : a * (a * (1 - a) * y) ≤ a * 1 := mul_le_mul_of_nonneg_left hG h1.le
  nlinarith

theorem slopeA_bound {p : ℝ × ℝ} (h : p ∈ ksUTri) {y : ℝ} (hy : 0 ≤ y)
    (hG : p.1 * (1 - p.1) * y ≤ 1) : |slopeA p y| ≤ 48 := by
  obtain ⟨f0, f1, -⟩ := fraction_mem (a := p.1) (d := p.2) h hy hG
  obtain ⟨h1, h2, h3⟩ := h
  have g0 : 0 ≤ p.1 * (1 - p.1) * y := mul_nonneg (mul_nonneg h1.le (by linarith)) hy
  unfold slopeA
  generalize p.2 * (1 + p.1 ^ 2 * y) = σ at f0 f1 ⊢
  generalize p.1 * (1 - p.1) * y = G at hG g0 ⊢
  have e0 : |1 - p.1 - p.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : |1 - G| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |σ| ≤ 1 := abs_le.2 ⟨by linarith, f1⟩
  have e3 : |4 * σ - 3| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  norm_num
  calc 16 * |1 - p.1 - p.2| * |1 - G| * |σ| * |4 * σ - 3| ≤ 16 * 1 * 1 * 1 * 3 := by gcongr
    _ = 48 := by norm_num

theorem numerA_bound {s a d q : ℝ} (hs : 0 ≤ s) (h : (a, d) ∈ ksUTri) (hq : 0 ≤ q)
    (hG : a * (1 - a) * q ≤ 1) : 0 ≤ numerA s a d q ∧ numerA s a d q ≤ 16 * (7 + s) := by
  obtain ⟨f0, f1, f2⟩ := fraction_mem h hq hG
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have g0 : 0 ≤ a * (1 - a) * q := mul_nonneg (mul_nonneg h1.le (by linarith)) hq
  have hd : d ≤ 1 := by linarith
  unfold numerA
  generalize d * (1 + a ^ 2 * q) = σ at f0 f1 ⊢
  generalize a * (1 - a) * q = G at hG g0 ⊢
  have s0 : 0 ≤ 1 - σ := by linarith
  have G0 : 0 ≤ 1 - G := by linarith
  have aq : 0 ≤ a * q := by positivity
  have e3 : 0 ≤ (1 - G) * (3 + σ ^ 2 * s) := by positivity
  have e4 : (1 - G) * (3 + σ ^ 2 * s) ≤ 3 + s := by
    have : σ ^ 2 ≤ 1 := by nlinarith
    calc (1 - G) * (3 + σ ^ 2 * s) ≤ 1 * (3 + 1 * s) := by gcongr; linarith
      _ = 3 + s := by ring
  constructor
  · refine mul_nonneg (by positivity) ?_
    have : 0 ≤ 4 * a * q := by linarith
    linarith
  · have e5 : d * (4 * a * q + (1 - G) * (3 + σ ^ 2 * s)) ≤ 7 + s := by
      have : d * ((1 - G) * (3 + σ ^ 2 * s)) ≤ 1 * (3 + s) := by gcongr
      nlinarith
    have e6 : 0 ≤ d * (4 * a * q + (1 - G) * (3 + σ ^ 2 * s)) := by
      refine mul_nonneg h2.le ?_
      have : 0 ≤ 4 * a * q := by linarith
      linarith
    calc 16 * d * (1 - σ) * (4 * a * q + (1 - G) * (3 + σ ^ 2 * s))
        = 16 * ((1 - σ) * (d * (4 * a * q + (1 - G) * (3 + σ ^ 2 * s)))) := by ring
      _ ≤ 16 * (1 * (7 + s)) := by gcongr; linarith
      _ = 16 * (7 + s) := by ring

theorem admissibleA {s : ℝ} (hs : 0 ≤ s) {p : ℝ × ℝ} (hp : p ∈ ksUTri) :
    p.1 ∈ Ioo (0 : ℝ) 1 ∧
      Admissible (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have ha : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨h1, by linarith⟩
  refine ⟨ha, admissible ha hs ?_⟩
  have h4 : p.1 * p.2 ≤ (1 - p.2) * (1 - p.1) := by nlinarith
  nlinarith [mul_pos h1 h2]

/-- **The self-energy class at fixed weights of the electron lines.** -/
theorem nodeA {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) {p : ℝ × ℝ} (hp : p ∈ ksUTri) :
    NodeAt p.1 (coefN p.2 s) (s * (p.1 * p.2) ^ 2) (poleA s p) (slopeA p) (primA p)
      (16 * (7 + s)) u (classA s u p) := by
  obtain ⟨ha, A⟩ := admissibleA hs hp
  refine ⟨ha, A, fun L hL => ?_, hasDerivAt_primA p, by simp [primA], by unfold slopeA; fun_prop,
    fun y hy hG => (slopeA_bound hp hy hG).trans (by linarith), ?_, fun L hL => ?_⟩
  · exact classA_eq ha (A.root_pos hL) (A.gap_pos hL.le) (A.mul_root_lt hL.le) hu hL
      (A.root_eq hL.le)
  · unfold poleA numerA rootA gapA
    have h1 := A.continuousOn_root
    have h2 : ContinuousOn (gap (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2)) (Ioi 0) := by
      unfold gap
      fun_prop
    refine ContinuousOn.div ?_ h2 fun L hL => (A.gap_pos (le_of_lt hL)).ne'
    fun_prop
  · have hq := A.root_nonneg hL.le
    have hg := A.gap_pos hL.le
    obtain ⟨n0, n1⟩ := numerA_bound (a := p.1) (d := p.2) hs hp hq (A.mul_root_lt hL.le).le
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 := div_gap_le A hL.le
    have h5 : 0 ≤ root (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) L /
        gap (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) L := div_nonneg hq hg.le
    have e0 : 0 ≤ 1 - p.1 - p.2 := by linarith
    unfold poleA rootA gapA
    rw [mul_div_assoc, abs_of_nonneg (mul_nonneg (mul_nonneg e0 n0) h5)]
    calc _ ≤ 1 * (16 * (7 + s)) * root (coefN p.2 s) (p.1 * (1 - p.1)) (s * (p.1 * p.2) ^ 2) L := by
          gcongr
          linarith
      _ = _ := by ring

/-! ### The vertex class -/

/-- The parameters of the vertex class: `β`, the weight `a` and the weight `d'` of the line that
carries only the external momentum. -/
abbrev Weights := ℝ × (ℝ × ℝ)

/-- The weight `d` of the lines with the external momentum. -/
def dB (z : Weights) : ℝ := z.2.2 + z.2.1 * z.1

/-- The cross term `X`. -/
def crossB (z : Weights) : ℝ := z.2.1 * z.1 - z.2.1 * dB z

/-- The integrand of the vertex class. -/
def classB (s u : ℝ) (z : Weights) (r : ℝ) : ℝ :=
  (1 - r) * ksDGB 1 u (ksUPtB r z.1) s ![1 - z.2.1 - z.2.2, z.2.2, (1 - r) * z.2.1]

/-- The root for the vertex class. -/
def rootB (s : ℝ) (z : Weights) (L : ℝ) : ℝ :=
  root (coefN (dB z) s) (z.2.1 * (1 - z.2.1)) (s * crossB z ^ 2) L

/-- The gap for the vertex class. -/
def gapB (s : ℝ) (z : Weights) (L : ℝ) : ℝ :=
  gap (coefN (dB z) s) (z.2.1 * (1 - z.2.1)) (s * crossB z ^ 2) L

/-- The numerator of the double pole of the vertex class, `t = X q`. -/
def numerB (a d t : ℝ) : ℝ :=
  16 * ((d - a * t) ^ 2 + 4 * (d - a * t) * (1 - d - (1 - a) * t) - 3 * (d - a * t) +
    (1 - d - (1 - a) * t) ^ 2 - 3 * (1 - d - (1 - a) * t) + 1)

/-- The numerator of the simple pole of the vertex class, `t = X y`. -/
def slopeB (a d t y : ℝ) : ℝ :=
  16 * (1 + a ^ 2 * y) * ((1 - d - (1 - a) * t) * ((1 - d - (1 - a) * t) - 1)) +
    16 * (1 - a * (1 - a) * y) * (2 * (d - a * t) * (1 - d - (1 - a) * t) - (d - a * t) -
      (1 - d - (1 - a) * t)) +
    16 * (1 + (1 - a) ^ 2 * y) * ((d - a * t) * ((d - a * t) - 1))

/-- The identity of the vertex class at the root. -/
theorem classB_eq {a b d s u L q g : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hq : 0 < q) (hg : 0 < g)
    (hG : a * (1 - a) * q < 1) (hu : 0 < u) (hL : 0 < L) (e : s * (a * b - a * (d + a * b)) ^ 2 *
      q ^ 2 - (coefN (d + a * b) s + a * (1 - a) * L) * q + L = 0) :
    a * (1 - a * (1 - a) * q) / ((1 + a ^ 2 * q) ^ 2 * g) *
        classB s u (b, (a, d)) (a * q / (1 + a ^ 2 * q)) =
      a * numerB a (d + a * b) ((a * b - a * (d + a * b)) * q) * q / g / (L + u) ^ 2 +
        a * slopeB a (d + a * b) ((a * b - a * (d + a * b)) * q) q *
          ((1 - a * (1 - a) * q) / g) / (L + u) := by
  have ha0 := ha.1
  have h1 : 0 < 1 + a ^ 2 * q := by positivity
  have h2 : 0 < 1 - a * (1 - a) * q := by linarith
  have h3 : 0 < L + u := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = a * q / (1 + a ^ 2 * q) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have e1 : 1 - r = (1 - a * (1 - a) * q) / (1 + a ^ 2 * q) := by
    rw [hr, eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have r1 : 0 < 1 - r := by rw [e1]; positivity
  have eS : 1 - a - d + d + (1 - r) * a = 1 / (1 + a ^ 2 * q) := by
    rw [e1, eq_div_iff h1.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ h1.ne']
    ring
  have eb : r * b / (1 - (1 - r)) = b := by
    rw [sub_sub_cancel]
    field_simp
  have ec : r * (1 - b) / (1 - (1 - r)) = 1 - b := by
    rw [sub_sub_cancel]
    field_simp
  have s0 : ksNSigB0 (ksUPtB r b) ![1 - a - d, d, (1 - r) * a] =
      d + a * b - a * ((a * b - a * (d + a * b)) * q) := by
    simp only [ksNSigB0, ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [eS, eb, e1]
    field_simp
    ring
  have s1 : ksNSigB1 (ksUPtB r b) ![1 - a - d, d, (1 - r) * a] =
      1 - (d + a * b) - (1 - a) * ((a * b - a * (d + a * b)) * q) := by
    simp only [ksNSigB1, ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [eS, ec, e1, hr]
    field_simp
    ring
  have eE : (1 - r) * a * (((1 - (1 - r)) * 1 ^ 2 + (1 - r) * u + r * b * (1 - r * b) * s) /
      ((1 - r) * (1 - (1 - r)))) =
      a + (1 - a * (1 - a) * q) / q * u + a * b * (1 - r * b) * s := by
    have h6 : (1 - r) * a / r = (1 - a * (1 - a) * q) / q := by
      rw [e1, hr]
      field_simp
    rw [sub_sub_cancel, ← h6]
    field_simp
  have eD : ksDDB 1 u (ksUPtB r b) s ![1 - a - d, d, (1 - r) * a] =
      (1 - a * (1 - a) * q) / q * (L + u) := by
    simp only [ksDDB, ksNEB, ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [eS, eb, eE, e1, hr]
    unfold coefN at e
    rw [← sub_eq_zero]
    field_simp
    linear_combination -(1 + a ^ 2 * q) * e
  have h9 : 0 < (1 - a * (1 - a) * q) / q * (L + u) := by positivity
  simp only [classB, ksDGB]
  rw [← hr, s0, s1, eD]
  simp only [ksUPtB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [eS]
  unfold ksNeB ksNh00 ksNh01 ksNh11 numerB slopeB
  generalize d + a * b - a * ((a * b - a * (d + a * b)) * q) = x
  generalize 1 - (d + a * b) - (1 - a) * ((a * b - a * (d + a * b)) * q) = z
  rw [show 1 - (1 - r) = r by ring, e1, hr]
  field_simp
  ring

theorem slopeB_eq (a d X y : ℝ) :
    slopeB a d (X * y) y = 16 * ((X * y) ^ 2 - 1) + 16 * (a - d) * (1 - a - d) * y := by
  unfold slopeB
  ring

/-- The part with a double pole of the vertex class. -/
def poleB (s : ℝ) (z : Weights) (L : ℝ) : ℝ :=
  z.2.1 * numerB z.2.1 (dB z) (crossB z * rootB s z L) * rootB s z L / gapB s z L

/-- The primitive in the root of the simple pole of the vertex class. -/
def primB (z : Weights) (y : ℝ) : ℝ :=
  16 * z.2.1 * (crossB z ^ 2 * y ^ 3 / 3 - y +
    (z.2.1 - dB z) * (1 - z.2.1 - dB z) * y ^ 2 / 2)

theorem hasDerivAt_primB (z : Weights) (y : ℝ) :
    HasDerivAt (primB z) (z.2.1 * slopeB z.2.1 (dB z) (crossB z * y) y) y := by
  have h1 : ∀ n : ℕ, HasDerivAt (fun y : ℝ => y ^ (n + 1)) ((n + 1 : ℕ) * y ^ n) y := fun n => by
    simpa using hasDerivAt_pow (n + 1) y
  have h0 : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y
  refine (((((h1 2).const_mul (crossB z ^ 2)).div_const 3).fun_sub h0).fun_add
    (((h1 1).const_mul ((z.2.1 - dB z) * (1 - z.2.1 - dB z))).div_const 2)).const_mul
      (16 * z.2.1) |>.congr_deriv ?_
  rw [slopeB_eq]
  push_cast
  ring

/-- The parameter domain of the vertex class. -/
def domB : Set Weights := Ioo 0 1 ×ˢ ksUTri

/-- The shifted fractions of the vertex class lie in `[0, 1]`. -/
theorem fractions_mem {z : Weights} (hz : z ∈ domB) {y : ℝ} (hy : 0 ≤ y)
    (hG : z.2.1 * (1 - z.2.1) * y ≤ 1) :
    (0 ≤ dB z - z.2.1 * (crossB z * y) ∧ dB z - z.2.1 * (crossB z * y) ≤ 1) ∧
      0 ≤ 1 - dB z - (1 - z.2.1) * (crossB z * y) ∧
        1 - dB z - (1 - z.2.1) * (crossB z * y) ≤ 1 := by
  obtain ⟨b, a, d⟩ := z
  obtain ⟨⟨b0, b1⟩, a0, d0, h3⟩ := hz
  simp only [crossB, dB] at *
  have e0 : 0 ≤ 1 - a - d := by linarith
  have e1 : 0 ≤ 1 - b := by linarith
  have ay : 0 ≤ a * y := mul_nonneg a0.le hy
  have g1 : 0 ≤ 1 - a * (1 - a) * y := by linarith
  have g2 : 0 ≤ 1 + a ^ 2 * y := by positivity
  have g3 : 0 ≤ 1 + a ^ 2 * y - a * b * y := by
    nlinarith [mul_nonneg ay e1]
  have g4 : 0 ≤ 1 + a ^ 2 * y - a * (1 - b) * y := by
    nlinarith [mul_nonneg ay b0.le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : 0 ≤ d * (1 + a ^ 2 * y) + a * b * (1 - a * (1 - a) * y) := by positivity
    linarith
  · have : 0 ≤ (1 - a - d) * (1 + a ^ 2 * y) + a * (1 - b) * (1 - a * (1 - a) * y) := by
      positivity
    linarith
  · have : 0 ≤ (1 - a - d) * (1 + a ^ 2 * y - a * b * y) + (1 - b) * a * d * y +
        (1 - b) * a * (1 - a * (1 - a) * y) := by positivity
    linarith
  · have : 0 ≤ (1 - a - d) * a * b * y + d * (1 + a ^ 2 * y - a * (1 - b) * y) +
        a * b * (1 - a * (1 - a) * y) := by positivity
    linarith

theorem admissibleB {s : ℝ} (hs : 0 ≤ s) {z : Weights} (hz : z ∈ domB) :
    z.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      Admissible (coefN (dB z) s) (z.2.1 * (1 - z.2.1)) (s * crossB z ^ 2) := by
  obtain ⟨b, a, d⟩ := z
  obtain ⟨⟨b0, b1⟩, a0, d0, h3⟩ := hz
  simp only [crossB, dB] at *
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨a0, by linarith⟩
  refine ⟨ha, admissible ha hs ?_⟩
  have e0 : 0 < 1 - a - d := by linarith
  have e1 : 0 < 1 - b := by linarith
  -- the difference is a sum of products of three of the four line weights
  have : 0 ≤ (1 - a - d) * d * (a * (1 - b)) + (1 - a - d) * d * (a * b) +
      (1 - a - d) * (a * (1 - b)) * (a * b) + d * (a * (1 - b)) * (a * b) := by positivity
  nlinarith

theorem numerB_bound {a d t : ℝ} (h0 : 0 ≤ d - a * t ∧ d - a * t ≤ 1)
    (h1 : 0 ≤ 1 - d - (1 - a) * t ∧ 1 - d - (1 - a) * t ≤ 1) : |numerB a d t| ≤ 80 := by
  unfold numerB
  generalize d - a * t = x at h0 ⊢
  generalize 1 - d - (1 - a) * t = y at h1 ⊢
  obtain ⟨x0, x1⟩ := h0
  obtain ⟨y0, y1⟩ := h1
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg x0 y0, mul_nonneg x0 (sub_nonneg.2 x1),
    mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 y1)]

/-- **The vertex class at fixed weights of the electron lines.** -/
theorem nodeB {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) {z : Weights} (hz : z ∈ domB) :
    NodeAt z.2.1 (coefN (dB z) s) (s * crossB z ^ 2) (poleB s z)
      (fun y => z.2.1 * slopeB z.2.1 (dB z) (crossB z * y) y) (primB z)
      (80 / (1 - z.2.1)) u (classB s u z) := by
  obtain ⟨ha, A⟩ := admissibleB hs hz
  have a1 : 0 < 1 - z.2.1 := by linarith [ha.2]
  have hC : 80 ≤ 80 / (1 - z.2.1) := by
    rw [le_div_iff₀ a1]
    linarith [ha.1]
  refine ⟨ha, A, fun L hL => ?_, hasDerivAt_primB z, by simp [primB], by unfold slopeB; fun_prop,
    fun y hy hG => ?_, ?_, fun L hL => ?_⟩
  · exact classB_eq (b := z.1) (d := z.2.2) ha (A.root_pos hL) (A.gap_pos hL.le)
      (A.mul_root_lt hL.le) hu hL (A.root_eq hL.le)
  · obtain ⟨⟨x0, x1⟩, y0, y1⟩ := fractions_mem hz hy hG
    obtain ⟨⟨b0, b1⟩, h1, h2, h3⟩ := hz
    have hd : 0 ≤ dB z ∧ dB z ≤ 1 := by
      have := mul_nonneg h1.le b0.le
      have := mul_nonneg h1.le (sub_nonneg.2 b1.le)
      constructor <;> unfold dB <;> nlinarith
    have e1 : |z.2.1 * (16 * ((crossB z * y) ^ 2 - 1))| ≤ 16 := by
      have t0 : |crossB z * y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have t1 : (crossB z * y) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) t0
      have t2 : |16 * ((crossB z * y) ^ 2 - 1)| ≤ 16 :=
        abs_le.2 ⟨by nlinarith [sq_nonneg (crossB z * y)], by linarith⟩
      rw [abs_mul, abs_of_pos h1]
      nlinarith [abs_nonneg (16 * ((crossB z * y) ^ 2 - 1)), ha.2]
    have e2 : |z.2.1 * (16 * (z.2.1 - dB z) * (1 - z.2.1 - dB z) * y)| ≤ 16 / (1 - z.2.1) := by
      have t1 : |z.2.1 - dB z| ≤ 1 := abs_le.2 ⟨by linarith [hd.2], by linarith [hd.1, ha.2]⟩
      have t2 : |1 - z.2.1 - dB z| ≤ 1 := abs_le.2 ⟨by linarith [hd.2, ha.2], by linarith [hd.1]⟩
      have t3 : z.2.1 * y ≤ 1 / (1 - z.2.1) := by
        rw [le_div_iff₀ a1]
        linarith
      have t4 : 0 ≤ z.2.1 * y := mul_nonneg h1.le hy
      rw [show z.2.1 * (16 * (z.2.1 - dB z) * (1 - z.2.1 - dB z) * y) =
        16 * ((z.2.1 - dB z) * (1 - z.2.1 - dB z)) * (z.2.1 * y) by ring, abs_mul, abs_mul,
        abs_mul, abs_of_nonneg t4]
      norm_num
      calc 16 * (|z.2.1 - dB z| * |1 - z.2.1 - dB z|) * (z.2.1 * y)
          ≤ 16 * (1 * 1) * (1 / (1 - z.2.1)) := by gcongr
        _ = _ := by ring
    have e3 : 16 ≤ 16 / (1 - z.2.1) := by
      rw [le_div_iff₀ a1]
      linarith [ha.1]
    rw [slopeB_eq, mul_add]
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
    calc 16 + 16 / (1 - z.2.1) ≤ 16 / (1 - z.2.1) + 16 / (1 - z.2.1) := by linarith
      _ ≤ 80 / (1 - z.2.1) := by
          rw [← add_div]
          gcongr
          norm_num
  · unfold poleB numerB rootB gapB
    have h1 := A.continuousOn_root
    have h2 : ContinuousOn (gap (coefN (dB z) s) (z.2.1 * (1 - z.2.1)) (s * crossB z ^ 2))
        (Ioi 0) := by
      unfold gap
      fun_prop
    refine ContinuousOn.div ?_ h2 fun L hL => (A.gap_pos (le_of_lt hL)).ne'
    fun_prop
  · have hq := A.root_nonneg hL.le
    have hg := A.gap_pos hL.le
    obtain ⟨f0, f1⟩ := fractions_mem hz hq (A.mul_root_lt hL.le).le
    have n1 := numerB_bound f0 f1
    have h4 := div_gap_le A hL.le
    have h5 := div_nonneg hq hg.le
    unfold poleB rootB gapB
    rw [mul_div_assoc, abs_mul, abs_mul, abs_of_nonneg h5, abs_of_pos ha.1]
    calc _ ≤ 1 * 80 * root (coefN (dB z) s) (z.2.1 * (1 - z.2.1)) (s * crossB z ^ 2) L := by
          gcongr
          exact ha.2.le
      _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hC hq

end

end QED.FourLoop.DressedLoop.Bridge

end
