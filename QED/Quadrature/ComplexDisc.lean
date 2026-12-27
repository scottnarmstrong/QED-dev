/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ComplexJoin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomials on a disc and a path inside the disc

The approximate functions of a panel are polynomials in the variable `z` with `T = (α + η z) / m`.
The bound of the residuals is a bound of the coefficients, so it holds on the whole disc `|z| ≤ 1`,
and not only on the segment. Therefore the functions can be used on any path in the disc: the centre
of the disc may be a singular point of the system, and the path goes around it.

`residual_disc` is the bound of the residual on the disc. A path is a list of segments
`z = (a + b u) / q`, `|u| ≤ 1`; `leg` is the step over one segment, and `Near.disc` the step from
`z = -1` to `z = 1`.
-/

@[expose] public section

open Polynomial
open QED.Quadrature.Residual (Code)

namespace QED.Quadrature.ComplexPanel

open P2

/-! ### Values at complex numbers -/

theorem aevC (z : ℂ) (c : ℤ) : aeval z (C c) = (c : ℂ) := by simp

/-- The value of a pair of polynomials at a complex number. -/
noncomputable def evC (z : ℂ) (F : P2 ℤ[X]) : ℂ := aeval z F.re + aeval z F.im * Complex.I

theorem evC_add (z : ℂ) (F G : P2 ℤ[X]) : evC z (F.add G) = evC z F + evC z G := by
  simp only [evC, P2.add, map_add]; ring
theorem evC_mul (z : ℂ) (F G : P2 ℤ[X]) : evC z (F.mul G) = evC z F * evC z G := by
  simp only [evC, P2.mul, map_add, map_sub, map_mul]
  linear_combination (- (aeval z F.im : ℂ) * aeval z G.im) * Complex.I_mul_I
theorem evC_real (z : ℂ) (F : ℤ[X]) : evC z (P2.real F) = aeval z F := by simp [evC, P2.real]

theorem evC_hom (z : ℂ) (τ : P2 ℤ[X]) {m : ℕ} (hm : m ≠ 0) : ∀ (l : List ℤ) (d : ℕ),
    l.length ≤ d + 1 → evC z (P2.hom τ (C (m : ℤ)) l d) = (m : ℂ) ^ d * cev l (evC z τ / m)
  | [], _, _ => by simp [P2.hom, evC_real, cev]
  | c :: l, d, h => by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [P2.hom, evC_add, evC_mul, evC_real, cev_cons]
    rcases d with _ | d
    · obtain rfl : l = [] := by simpa using h
      simp [P2.hom, evC_real, cev]
    · rw [Nat.add_sub_cancel, evC_hom z τ hm l d (by simpa using h)]
      simp only [map_mul, map_pow, map_intCast, aevC, Int.cast_natCast]
      field_simp
      ring

theorem evC_prod (z : ℂ) (τ : P2 ℤ[X]) {m : ℕ} (hm : m ≠ 0) : ∀ F : List (List ℤ),
    evC z (P2.prod τ (C (m : ℤ)) F) = (m : ℂ) ^ deg F * pev F (evC z τ / m)
  | [] => by simp [P2.prod, evC_real, deg, pev]
  | f :: F => by
    rw [P2.prod, evC_mul, evC_hom z τ hm f _ (by omega), evC_prod z τ hm F, deg_cons, pev_cons,
      pow_add]
    ring

namespace Panel
variable (P : Panel)

/-- The approximate function at the point `z` of the disc. -/
noncomputable def fnC (i : ℕ) (z : ℂ) : ℂ := evC z (solP (P.sol.getD i ([], []))) / 2 ^ P.p

/-- Its derivative. -/
noncomputable def derC (i : ℕ) (z : ℂ) : ℂ := evC z (derP (P.sol.getD i ([], []))) / 2 ^ P.p

/-- The point `T` for the point `z` of the disc. -/
noncomputable def ptC (z : ℂ) : ℂ :=
  ((P.α.re + P.α.im * Complex.I) + (P.η.re + P.η.im * Complex.I) * z) / P.m

theorem hasDerivAt_fnC (i : ℕ) (z : ℂ) : HasDerivAt (P.fnC i) (P.derC i z) z :=
  ((Polynomial.hasDerivAt_aeval (spoly (P.sol.getD i ([], [])).1) z).add
    ((Polynomial.hasDerivAt_aeval (spoly (P.sol.getD i ([], [])).2) z).mul_const
      Complex.I)).div_const _

theorem fnC_ofReal (i : ℕ) (x : ℝ) : P.fnC i x = P.fn i x := by
  have h (r : ℤ[X]) : aeval (x : ℂ) r = ((aeval x r : ℝ) : ℂ) :=
    aeval_algebraMap_apply ℂ x r
  simp only [fnC, fn, evC, solP, P2.map, P2.toC, atR_apply, h]

theorem ptC_ofReal (x : ℝ) : P.ptC x = P.pt x := by
  rw [ptC, pt]; push_cast; ring

end Panel

theorem evC_lin (P : Panel) (z : ℂ) : evC z (lin P.α P.η) / P.m = P.ptC z := by
  simp only [evC, lin, Panel.ptC, map_add, map_mul, aevC, aeval_X]
  ring

theorem evC_sumP {P : Panel} (hm : P.m ≠ 0) (z : ℂ) (d : ℕ) : ∀ l : List (ℕ × List ℤ),
    (∀ e ∈ l, e.2.length ≤ d + 1) → evC z (sumP (lin P.α P.η) P.m d P.sol l) =
      (P.m : ℂ) ^ d * 2 ^ P.p * (l.map fun e => cev e.2 (P.ptC z) * P.fnC e.1 z).sum
  | [], _ => by simp [sumP, evC_real]
  | e :: l, h => by
    rw [sumP, evC_add, evC_mul, evC_hom z _ hm _ _ (h e (by simp)), evC_lin,
      evC_sumP hm z d l fun e' he => h e' (by simp [he]), List.map_cons, List.sum_cons, Panel.fnC]
    have h2 : (2 : ℂ) ^ P.p ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp

theorem norm_aeval_le {r : ℤ[X]} {n e : ℕ}
    (h : ∀ k, |r.coeff k| ≤ 2 ^ e ∧ (k < 0 ∨ 0 + n ≤ k → r.coeff k = 0)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖aeval z r‖ ≤ n * 2 ^ e := by
  have hd : r.natDegree < n ∨ r = 0 := by
    by_cases h0 : r = 0
    · exact Or.inr h0
    · refine Or.inl (lt_of_not_ge fun h1 => h0 ?_)
      exact leadingCoeff_eq_zero.1 ((h r.natDegree).2 (Or.inr (by omega)))
  rcases hd with hd | rfl
  · rw [aeval_eq_sum_range' hd]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    calc |(r.coeff k : ℝ)| * ‖z‖ ^ k ≤ 2 ^ e * 1 := mul_le_mul (by exact_mod_cast (h k).1)
          (pow_le_one₀ (norm_nonneg _) hz) (by positivity) (by positivity)
      _ = 2 ^ e := mul_one _
  · simp only [map_zero, norm_zero]; positivity

/-- **The residual of one equation on the disc.** -/
theorem residual_disc {P : Panel} {w n k e i : ℕ} {r : RowD} (hs : solTest P.a n P.sol = true)
    (hm : P.m ≠ 0) (h : rowTest P w n k e
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) r = true) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h0 : pev r.den (P.ptC z) ≠ 0) :
    ‖P.derC i z - P.dir * r.rhs (fun j => P.fnC j z) (P.ptC z)‖ *
      (P.m * (P.m ^ deg r.den * ‖pev r.den (P.ptC z)‖) * 2 ^ P.p) ≤ 2 * (k * 2 ^ e) := by
  obtain ⟨h1, h2⟩ := rowTest_coeff hs h
  have hent : ∀ e ∈ r.ent, e.2.length ≤ deg r.den + 1 := by
    simp only [rowTest, Bool.and_eq_true] at h
    exact fun e he => (entTest_get h.1 e he).2
  have g1 := norm_aeval_le h1 hz
  have g2 := norm_aeval_le h2 hz
  have g3 : ‖evC z (resP P (P.sol.getD i ([], [])) r)‖ ≤ 2 * (k * 2 ^ e) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]; linarith
  have hmC : (P.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2p : (2 : ℂ) ^ P.p ≠ 0 := pow_ne_zero _ two_ne_zero
  have e2 : evC z (⟨C (-P.η.re), C (-P.η.im)⟩ : P2 ℤ[X]) = -(P.dir * P.m) := by
    rw [Panel.dir, div_mul_cancel₀ _ hmC]
    simp [evC]; ring
  have e3 : evC z (derP (P.sol.getD i ([], []))) = P.derC i z * 2 ^ P.p := by
    rw [Panel.derC, div_mul_cancel₀ _ h2p]
  have e4 : (r.ent.map fun e => cev e.2 (P.ptC z) * P.fnC e.1 z).sum =
      pev r.den (P.ptC z) * r.rhs (fun j => P.fnC j z) (P.ptC z) := by
    rw [RowD.rhs, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    field_simp
  have key : evC z (resP P (P.sol.getD i ([], [])) r) =
      (P.derC i z - P.dir * r.rhs (fun j => P.fnC j z) (P.ptC z)) *
        (P.m * (P.m ^ deg r.den * pev r.den (P.ptC z)) * 2 ^ P.p) := by
    rw [resP, evC_add, evC_mul, evC_mul, evC_mul, evC_real, evC_prod z _ hm, evC_lin, e2, e3,
      evC_sumP hm z _ _ hent, e4]
    simp only [aevC, Int.cast_natCast]
    ring
  rw [key, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_ofNat] at g3
  linarith

/-! ### A segment in the disc -/

/-- **A segment in the disc**: `z = (a + b u) / q`, `|u| ≤ 1`, with `s` pieces for the test of the
growth and the bounds `G` of the growth on the pieces. -/
structure Leg where
  a : P2 ℤ
  b : P2 ℤ
  q : ℕ
  s : ℕ
  G : List ℕ

namespace Leg

/-- The point `z` of the segment. -/
noncomputable def z (g : Leg) (u : ℝ) : ℂ :=
  ((g.a.re + g.a.im * Complex.I) + (g.b.re + g.b.im * Complex.I) * u) / g.q

/-- The direction of the segment. -/
noncomputable def dir (g : Leg) : ℂ := (g.b.re + g.b.im * Complex.I) / g.q

theorem hasDerivAt_z (g : Leg) (u : ℝ) : HasDerivAt g.z g.dir u := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  refine (((h.const_mul (g.b.re + g.b.im * Complex.I : ℂ)).const_add
    (g.a.re + g.a.im * Complex.I : ℂ)).div_const (g.q : ℂ)).congr_deriv ?_
  rw [mul_one, dir]

end Leg

/-- The segment in the variable `T`, as a panel with the same functions and weights. -/
def Panel.along (P : Panel) (g : Leg) : Panel :=
  { P with
    α := kadd ⟨Int.mul g.q P.α.re, Int.mul g.q P.α.im⟩ (kmul P.η g.a)
    η := kmul P.η g.b
    m := Nat.mul P.m g.q }

theorem pt_along (P : Panel) (g : Leg) (hq : g.q ≠ 0) (u : ℝ) :
    (P.along g).pt u = P.ptC (g.z u) := by
  have hq' : (g.q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [Panel.pt, Panel.ptC, Leg.z]
  simp only [Panel.along, kadd_eq, kmul_eq, P2.add, P2.mul, Nat.mul_eq, Int.mul_def]
  rcases eq_or_ne (P.m : ℂ) 0 with hm | hm
  · push_cast; rw [hm]; simp
  · push_cast
    field_simp
    linear_combination (-(P.η.im : ℂ) * g.a.im - P.η.im * g.b.im * u) * Complex.I_mul_I

theorem dir_along (P : Panel) (g : Leg) : (P.along g).dir = P.dir * g.dir := by
  rw [Panel.dir, Panel.dir, Leg.dir, div_mul_div_comm]
  simp only [Panel.along, kmul_eq, P2.mul, Nat.mul_eq]
  push_cast
  congr 1
  linear_combination (-(P.η.im : ℂ) * g.b.im) * Complex.I_mul_I

/-- Both ends of the segment are in the disc. -/
def Leg.inside (g : Leg) : Bool :=
  and (decide ((g.a.re + g.b.re) ^ 2 + (g.a.im + g.b.im) ^ 2 ≤ (g.q : ℤ) ^ 2))
    (decide ((g.a.re - g.b.re) ^ 2 + (g.a.im - g.b.im) ^ 2 ≤ (g.q : ℤ) ^ 2))

/-- **The test of the growth**: for one row on one piece of the segment it is at most `g / Y`. The
number `N` is the number of the functions. -/
def growRow (P : Panel) (N : ℕ) (l : Leg) (t Y : ℕ) (r : RowD) (u : ℕ) : Bool :=
  let Q := P.along l
  let δ := lowProd (piece Q l.s t) Q.η (Nat.mul l.s Q.m) r.den
  and (and (Nat.ble 1 δ) (and (Nat.ble 1 u) (entTest N (deg r.den) r.ent)))
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul (upper Q.η)
      (rowSum (piece Q l.s t) Q.η (Nat.mul l.s Q.m) (deg r.den) Q.wt r.ent))
        (Nat.pow 10 r.den.length)) Y)
      (Nat.mul (Nat.mul 4 (l.G.getD t 0)) (Nat.mul u (Nat.mul (Nat.mul l.s Q.m) δ))))

/-- The test of the growth for all rows on all pieces of the segment. -/
def growTest (P : Panel) (S : List RowD) (N Y : ℕ) (l : Leg) : Bool :=
  Nat.rec true (fun t ih => and (Nat.rec true (fun i ih => and (growRow P N l t Y
    (S.getD i ⟨[], []⟩) (P.wt.getD i 0)) ih) N) ih) l.s

/-- **The test of the residual** of one row on one piece of the segment: it is at most `dn / dd`
times the weight. -/
def restRow (P : Panel) (l : Leg) (t k dn dd : ℕ) (r : RowD) (u e : ℕ) : Bool :=
  let Q := P.along l
  Nat.ble (Nat.mul (Nat.mul (upper l.b) (Nat.mul k (Nat.pow 2 e)))
    (Nat.mul (Nat.mul (Nat.pow 10 r.den.length) (Nat.pow (Nat.mul l.s l.q) (deg r.den))) dd))
      (Nat.mul (Nat.mul dn u) (Nat.mul (Nat.mul Q.m
        (lowProd (piece Q l.s t) Q.η (Nat.mul l.s Q.m) r.den)) (Nat.pow 2 P.p)))

/-- The test of the residuals for all rows on all pieces of the segment. -/
def restTest (P : Panel) (S : List RowD) (k dn dd : ℕ) (E : List ℕ) (l : Leg) : Bool :=
  Nat.rec true (fun t ih => and (Nat.rec true (fun i ih => and (restRow P l t k dn dd
    (S.getD i ⟨[], []⟩) (P.wt.getD i 0) (E.getD i 0)) ih) P.sol.length) ih) l.s

theorem inside_norm {g : Leg} (hq : 0 < g.q) (h : g.inside = true) {u : ℝ} (hu : |u| ≤ 1) :
    ‖g.z u‖ ≤ 1 := by
  rw [Leg.inside, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have hqR : (0 : ℝ) < g.q := by exact_mod_cast hq
  have key (c d : ℤ) (h : c ^ 2 + d ^ 2 ≤ (g.q : ℤ) ^ 2) :
      ((c : ℂ) + d * Complex.I) / g.q ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_natCast, div_le_one hqR]
    refine abs_le_of_sq_le_sq' ?_ hqR.le |>.2
    have := toC_sq (c : ℝ) (d : ℝ)
    simp only [P2.toC] at this
    push_cast at this
    rw [this]; exact_mod_cast h
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have h3 := (convex_closedBall (0 : ℂ) 1) (key _ _ h.1) (key _ _ h.2)
    (a := (1 + u) / 2) (b := (1 - u) / 2) (by linarith) (by linarith) (by ring)
  rw [mem_closedBall_zero_iff] at h3
  refine le_of_eq_of_le (congrArg _ ?_) h3
  simp only [Complex.real_smul, Leg.z]
  push_cast; ring

/-- The point of the segment as a point of one piece. -/
theorem ptC_piece (P : Panel) (l : Leg) {s : ℕ} (hm : 0 < P.m) (hq : 0 < l.q) (hs0 : 0 < s)
    (t : ℕ) (x : ℝ) : P.ptC (l.z x) = point (piece (P.along l) s t) (P.along l).η
      (Nat.mul s (P.along l).m) (s * (x - (-1 + 2 * t / s)) - 1) := by
  set Q := P.along l with hQdef
  have hQm : 0 < Q.m := Nat.mul_pos hm hq
  rw [← pt_along P l hq.ne', ← hQdef]
  have hmC : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hQm.ne'
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have e1 : (piece Q s t).re = s * Q.α.re + (2 * t + 1 - s) * Q.η.re := by
    change (s : ℤ) * Q.α.re + Int.subNatNat (2 * t + 1) s * Q.η.re = _
    rw [Int.subNatNat_eq_coe]; push_cast; rfl
  have e2 : (piece Q s t).im = s * Q.α.im + (2 * t + 1 - s) * Q.η.im := by
    change (s : ℤ) * Q.α.im + Int.subNatNat (2 * t + 1) s * Q.η.im = _
    rw [Int.subNatNat_eq_coe]; push_cast; rfl
  rw [Panel.pt, point]
  simp only [P2.map, P2.toC, eq_intCast, e1, e2, Nat.mul_eq]
  push_cast
  field_simp
  ring

/-- **The step over one piece of a segment in the disc**, for functions `A` that solve the system up
to the error `ρ`. -/
theorem leg_piece {P : Panel} {S : List RowD} {l : Leg} {N Y t : ℕ}
    (hm : 0 < P.m) (hq : 0 < l.q) (hs0 : 0 < l.s) (hY : 0 < Y) (hin : l.inside = true)
    (h2 : ∀ i < N, growRow P N l t Y (S.getD i ⟨[], []⟩) (P.wt.getD i 0) = true) (ht : t < l.s)
    {Z : ℕ → ℂ → ℂ} (hZ : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∃ u ∈ Set.Icc (-1 : ℝ) 1, z = l.z u) →
      (∀ i < N, pev (S.getD i ⟨[], []⟩).den (P.ptC z) ≠ 0) → ∀ i < N,
        HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.ptC z)) (P.ptC z)) (P.ptC z))
    {A A' : ℕ → ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ i z, HasDerivAt (A i) (A' i z) z)
    (hres : ∀ x ∈ Set.Icc (-1 + 2 * t / l.s : ℝ) (-1 + 2 * (t + 1 : ℕ) / l.s), |x| ≤ 1 → ∀ i < N,
      pev (S.getD i ⟨[], []⟩).den (P.ptC (l.z x)) ≠ 0 →
      ‖l.dir * (A' i (l.z x) - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => A j (l.z x))
        (P.ptC (l.z x)))‖ ≤ (P.wt.getD i 0 : ℝ) * ρ)
    {e : ℝ} (he : 0 ≤ e) (h0 : ∀ i < N, ‖Z i (P.ptC (l.z (-1 + 2 * t / l.s))) -
      A i (l.z (-1 + 2 * t / l.s))‖ ≤ (P.wt.getD i 0 : ℝ) * e) :
    ∀ i < N, ‖Z i (P.ptC (l.z (-1 + 2 * (t + 1 : ℕ) / l.s))) -
      A i (l.z (-1 + 2 * (t + 1 : ℕ) / l.s))‖ ≤
      (P.wt.getD i 0 : ℝ) * (Real.exp (2 * l.G.getD t 0 / Y) * (e + ρ * (2 / l.s))) := by
  set Q := P.along l with hQdef
  have hQm : 0 < Q.m := Nat.mul_pos hm hq
  have hQmR : (Q.m : ℝ) = P.m * l.q := by
    rw [hQdef]; simp only [Panel.along, Nat.mul_eq]; push_cast; rfl
  have hmR : (0 : ℝ) < P.m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < l.q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < l.s := by exact_mod_cast hs0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have htR : (t : ℝ) + 1 ≤ l.s := by exact_mod_cast ht
  set s := l.s with hsdef
  set a : ℝ := -1 + 2 * t / s with ha
  set b : ℝ := -1 + 2 * (t + 1 : ℕ) / s with hb
  have hab : b - a = 2 / s := by rw [ha, hb]; push_cast; field_simp; ring
  have h2s : 0 < 2 / (s : ℝ) := by positivity
  have ha1 : -1 ≤ a := by
    rw [ha]; have : 0 ≤ 2 * (t : ℝ) / s := by positivity
    linarith
  have hb1 : b ≤ 1 := by
    rw [hb]; push_cast
    have : 2 * ((t : ℝ) + 1) / s ≤ 2 := by rw [div_le_iff₀ hsR]; linarith
    linarith
  have hpt : ∀ x : ℝ, P.ptC (l.z x) = point (piece Q s t) Q.η (Nat.mul s Q.m) (s * (x - a) - 1) :=
    ptC_piece P l hm hq hs0 t
  -- the bounds from the tests at one point
  have hpoint : ∀ x ∈ Set.Icc a b, ∀ i < N, 0 < P.wt.getD i 0 ∧
      pev (S.getD i ⟨[], []⟩).den (P.ptC (l.z x)) ≠ 0 ∧
      (∀ V : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ j < N, ‖V j‖ ≤ (P.wt.getD j 0 : ℝ) * M) →
        ‖P.dir * l.dir * (S.getD i ⟨[], []⟩).rhs V (P.ptC (l.z x))‖ ≤
          (P.wt.getD i 0 : ℝ) * (s * l.G.getD t 0 / Y * M)) ∧
      ‖l.dir * (A' i (l.z x) - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => A j (l.z x))
        (P.ptC (l.z x)))‖ ≤ (P.wt.getD i 0 : ℝ) * ρ := by
    intro x hx i hi
    set r := S.getD i ⟨[], []⟩ with hr
    have hx' : |(s : ℝ) * (x - a) - 1| ≤ 1 := by
      have h3 : x - a ≤ 2 / s := by linarith [hx.2]
      have h4 : (s : ℝ) * (x - a) ≤ 2 := by
        calc (s : ℝ) * (x - a) ≤ s * (2 / s) := mul_le_mul_of_nonneg_left h3 hsR.le
          _ = 2 := by field_simp
      have h5 : 0 ≤ (s : ℝ) * (x - a) := mul_nonneg hsR.le (by linarith [hx.1])
      rw [abs_le]; constructor <;> linarith
    have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have h3 := h2 i hi
    simp only [growRow, Bool.and_eq_true] at h3
    obtain ⟨⟨h4, h5, h5e⟩, h6⟩ := h3
    have hent : ∀ e ∈ r.ent, e.1 < N ∧ e.2.length ≤ deg r.den + 1 := entTest_get h5e
    obtain ⟨hne, -, hgr⟩ := rate_point (P := Q) hQm hs0 hY hx' hent h4 h6 (hpt x)
    have h5' : 0 < P.wt.getD i 0 := Nat.le_of_ble_eq_true h5
    exact ⟨h5', hne, by rw [← dir_along]; exact hgr, hres x hx hx1 i hi hne⟩
  have key := growth (n := N) (D := fun x i => Z i (P.ptC (l.z x)) - A i (l.z x))
    (D' := fun x i => (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.ptC (l.z x))) (P.ptC (l.z x)) *
      (P.dir * l.dir) - A' i (l.z x) * l.dir)
    (w := fun i => (P.wt.getD i 0 : ℝ)) (a := a) (b := b) (κ := s * l.G.getD t 0 / Y)
    (δ := ρ) (e := e)
    (by linarith) (fun i => by
      exact_mod_cast (hpoint a ⟨le_rfl, by linarith⟩ i i.2).1) (by positivity) (by positivity) he
    (fun x hx => hasDerivAt_pi.2 fun i => by
      have hx1 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have g1 := hZ (l.z x) (inside_norm hq hin hx1) ⟨x, abs_le.1 hx1, rfl⟩
        (fun i hi => (hpoint x hx i hi).2.1) i i.2
      have g2 : HasDerivAt (fun x => P.ptC (l.z x)) (P.dir * l.dir) x := by
        have := (P.along l).hasDerivAt_pt x
        rw [dir_along] at this
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
          (pt_along P l hq.ne' y).symm)
      exact (g1.comp_of_eq x g2 rfl).sub
        ((hA i (l.z x)).comp_of_eq x (l.hasDerivAt_z x) rfl))
    (fun x hx M hM hD i => by
      obtain ⟨-, -, h3, h4⟩ := hpoint x hx i i.2
      have h5 := h3 (fun j => Z j (P.ptC (l.z x)) - A j (l.z x)) M hM fun j hj => hD ⟨j, hj⟩
      rw [rhs_sub] at h5
      have e2 : (S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.ptC (l.z x))) (P.ptC (l.z x)) *
            (P.dir * l.dir) - A' i (l.z x) * l.dir =
          P.dir * l.dir * ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.ptC (l.z x))) (P.ptC (l.z x)) -
            (S.getD i ⟨[], []⟩).rhs (fun j => A j (l.z x)) (P.ptC (l.z x))) -
          l.dir * (A' i (l.z x) - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => A j (l.z x))
            (P.ptC (l.z x))) := by ring
      rw [e2, mul_add]
      exact (norm_sub_le _ _).trans (add_le_add h5 h4))
    (fun i => h0 i i.2)
  intro i hi
  have := key ⟨i, hi⟩
  rw [hab] at this
  have e3 : (s : ℝ) * l.G.getD t 0 / Y * (2 / s) = 2 * l.G.getD t 0 / Y := by field_simp
  rw [e3] at this
  exact this

/-- **The residual of an approximate solution on a segment.** -/
theorem rest_le {P : Panel} {S : List RowD} {l : Leg} {w n k dn dd t : ℕ} {E : List ℕ}
    (hs : solTest P.a n P.sol = true) (hm : 0 < P.m) (hq : 0 < l.q) (hs0 : 0 < l.s) (hdd : 0 < dd)
    (hin : l.inside = true)
    (h1 : ∀ i < P.sol.length, rowTest P w n k (E.getD i 0)
      ⟨Int.add P.α.re (Int.mul P.η.re (Int.ofNat (Nat.pow 2 w))),
        Int.add P.α.im (Int.mul P.η.im (Int.ofNat (Nat.pow 2 w)))⟩ (P.sol.map (kval w))
      (kslope w (P.sol.getD i ([], []))) (S.getD i ⟨[], []⟩) = true)
    {i : ℕ} (hi : i < P.sol.length)
    (h2 : restRow P l t k dn dd (S.getD i ⟨[], []⟩) (P.wt.getD i 0) (E.getD i 0) = true)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 + 2 * t / l.s : ℝ) (-1 + 2 * (t + 1 : ℕ) / l.s)) (hx1 : |x| ≤ 1)
    (hne : pev (S.getD i ⟨[], []⟩).den (P.ptC (l.z x)) ≠ 0) :
    ‖l.dir * (P.derC i (l.z x) - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => P.fnC j (l.z x))
      (P.ptC (l.z x)))‖ ≤ (P.wt.getD i 0 : ℝ) * (dn / dd) := by
  set Q := P.along l with hQdef
  have hQm : 0 < Q.m := Nat.mul_pos hm hq
  have hQmR : (Q.m : ℝ) = P.m * l.q := by
    rw [hQdef]; simp only [Panel.along, Nat.mul_eq]; push_cast; rfl
  have hmR : (0 : ℝ) < P.m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < l.q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < l.s := by exact_mod_cast hs0
  have hdR : (0 : ℝ) < dd := by exact_mod_cast hdd
  set s := l.s with hsdef
  set a : ℝ := -1 + 2 * t / s with ha
  have hab : x - a ≤ 2 / s := by
    have : -1 + 2 * ((t + 1 : ℕ) : ℝ) / s = a + 2 / s := by rw [ha]; push_cast; field_simp; ring
    linarith [hx.2]
  set r := S.getD i ⟨[], []⟩ with hr
  have hx' : |(s : ℝ) * (x - a) - 1| ≤ 1 := by
    have h4 : (s : ℝ) * (x - a) ≤ 2 := by
      calc (s : ℝ) * (x - a) ≤ s * (2 / s) := mul_le_mul_of_nonneg_left hab hsR.le
        _ = 2 := by field_simp
    have h5 : 0 ≤ (s : ℝ) * (x - a) := mul_nonneg hsR.le (by linarith [hx.1])
    rw [abs_le]; constructor <;> linarith
  have h8 := le_pev (Nat.mul_ne_zero hs0.ne' hQm.ne') hx' (piece Q s t) Q.η r.den
  have hp : P.ptC (l.z x) = point (piece Q s t) Q.η (s * Q.m) (s * (x - a) - 1) :=
    ptC_piece P l hm hq hs0 t x
  rw [← hp] at h8
  set δ := lowProd (piece Q s t) Q.η (s * Q.m) r.den with hδ
  have h9 := residual_disc hs hm.ne' (h1 i hi) (inside_norm hq hin hx1) hne
  rw [← hr] at h9
  set A := ‖pev r.den (P.ptC (l.z x))‖ with hA
  set d := deg r.den with hd
  set R := ‖P.derC i (l.z x) - P.dir * r.rhs (fun j => P.fnC j (l.z x)) (P.ptC (l.z x))‖ with hR
  have hA0 : 0 < A := norm_pos_iff.2 hne
  have h10 := upper_le l.b
  have h11 : ‖l.dir‖ = ‖(l.b.map (Int.castRingHom ℝ)).toC‖ / l.q := by
    rw [Leg.dir, norm_div, Complex.norm_natCast]
    simp [P2.map, P2.toC]
  set H := ‖(l.b.map (Int.castRingHom ℝ)).toC‖ with hH
  have h7' : (upper l.b : ℝ) * (k * 2 ^ E.getD i 0) * (10 ^ r.den.length * (s * l.q) ^ d * dd) ≤
      dn * P.wt.getD i 0 * (Q.m * δ * 2 ^ P.p) := by
    have := Nat.le_of_ble_eq_true h2
    simp only [Nat.mul_eq, Nat.pow_eq] at this
    exact_mod_cast this
  have hsm : ((s * Q.m : ℕ) : ℝ) = s * (P.m * l.q) := by rw [Nat.cast_mul, hQmR]
  rw [hsm, mul_pow] at h8
  rw [hQmR] at h7'
  set u : ℝ := (P.wt.getD i 0 : ℝ)
  set B := (k : ℝ) * 2 ^ E.getD i 0
  have hB : 0 ≤ B := by positivity
  have h2p : (0 : ℝ) < 2 ^ P.p := by positivity
  rw [norm_mul, h11, div_mul_eq_mul_div, div_le_iff₀ hqR, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ hdR]
  have hW : (0 : ℝ) <
      P.m * (10 ^ r.den.length * ((s : ℝ) ^ d * (P.m * l.q) ^ d * A)) * 2 ^ P.p := by
    positivity
  refine le_of_mul_le_mul_right ?_ hW
  have k1 : H * R * dd * (P.m * (10 ^ r.den.length * ((s : ℝ) ^ d * (P.m * l.q) ^ d * A)) * 2 ^ P.p)
      = (R * (P.m * (P.m ^ d * A) * 2 ^ P.p)) * (H * (10 ^ r.den.length * (s * l.q) ^ d * dd)) := by
    rw [mul_pow, mul_pow]; ring
  have k2 : (0 : ℝ) ≤ H * (10 ^ r.den.length * (s * l.q) ^ d * dd) := by positivity
  have k3 : (0 : ℝ) ≤ dn * u * (P.m * l.q) * 2 ^ P.p := by positivity
  calc _ = _ := k1
    _ ≤ 2 * B * (H * (10 ^ r.den.length * (s * l.q) ^ d * dd)) := mul_le_mul_of_nonneg_right h9 k2
    _ = 2 * H * (B * (10 ^ r.den.length * (s * l.q) ^ d * dd)) := by ring
    _ ≤ upper l.b * (B * (10 ^ r.den.length * (s * l.q) ^ d * dd)) :=
      mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = upper l.b * B * (10 ^ r.den.length * (s * l.q) ^ d * dd) := by ring
    _ ≤ _ := h7'
    _ = dn * u * (P.m * l.q) * 2 ^ P.p * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 k3
    _ = _ := by ring

/-! ### A path in the disc -/

/-- At the point `z` of the disc the functions are the functions `A`, up to `e` times the
weights. -/
def At (P : Panel) (N : ℕ) (Z A : ℕ → ℂ → ℂ) (z : ℂ) (e : ℝ) : Prop :=
  ∀ i < N, ‖Z i (P.ptC z) - A i z‖ ≤ (P.wt.getD i 0 : ℝ) * e

/-- `Z` solves the system at the points of the path where all denominators are not zero. -/
def SolvesOn (P : Panel) (S : List RowD) (N : ℕ) (L : List Leg) (Z : ℕ → ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → (∃ l ∈ L, ∃ u ∈ Set.Icc (-1 : ℝ) 1, z = l.z u) →
    (∀ i < N, pev (S.getD i ⟨[], []⟩).den (P.ptC z) ≠ 0) → ∀ i < N,
      HasDerivAt (Z i) ((S.getD i ⟨[], []⟩).rhs (fun j => Z j (P.ptC z)) (P.ptC z)) (P.ptC z)

/-- The functions `A` with the derivatives `A'` solve the system on the path up to the error `ρ`,
where the denominators are not zero. -/
def Solves' (P : Panel) (S : List RowD) (N : ℕ) (L : List Leg) (A A' : ℕ → ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∀ l ∈ L, ∀ x : ℝ, |x| ≤ 1 → ∀ i < N, pev (S.getD i ⟨[], []⟩).den (P.ptC (l.z x)) ≠ 0 →
    ‖l.dir * (A' i (l.z x) - P.dir * (S.getD i ⟨[], []⟩).rhs (fun j => A j (l.z x))
      (P.ptC (l.z x)))‖ ≤ (P.wt.getD i 0 : ℝ) * ρ

/-- The numbers of a segment are admitted, and the segment is in the disc. -/
def Leg.side (l : Leg) : Bool :=
  and (and (Nat.ble 1 l.q) (Nat.ble 1 l.s)) (and (Nat.beq l.G.length l.s) l.inside)

/-- **The step over a segment in the disc.** -/
theorem leg {P : Panel} {S : List RowD} {l : Leg} {N Y : ℕ} (hm : 0 < P.m) (hY : 0 < Y)
    (hl : l.side = true) (h2 : growTest P S N Y l = true) {Z A A' : ℕ → ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hA : ∀ i z, HasDerivAt (A i) (A' i z) z) (hr : Solves' P S N [l] A A' ρ)
    (hZ : SolvesOn P S N [l] Z) {e : ℝ} (he : 0 ≤ e) (h3 : At P N Z A (l.z (-1)) e) :
    At P N Z A (l.z 1) (Real.exp (2 * (l.G.sum : ℕ) / Y) * (e + 2 * ρ)) := by
  simp only [Leg.side, Bool.and_eq_true] at hl
  obtain ⟨⟨hq, hs0⟩, hG, hin⟩ := hl
  replace hq : 0 < l.q := Nat.le_of_ble_eq_true hq
  replace hs0 : 0 < l.s := Nat.le_of_ble_eq_true hs0
  replace hG : l.G.length = l.s := Nat.eq_of_beq_eq_true hG
  have hsR : (0 : ℝ) < l.s := by exact_mod_cast hs0
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have h2' := all_get (f := fun t => (Nat.rec true (fun i ih => and (growRow P N l t Y
    (S.getD i ⟨[], []⟩) (P.wt.getD i 0)) ih) N : Bool)) h2
  have key : ∀ t ≤ l.s, At P N Z A (l.z (-1 + 2 * t / l.s))
      (Real.exp (2 * ((l.G.take t).sum : ℕ) / Y) * (e + ρ * (2 * t / l.s))) := by
    intro t
    induction t with
    | zero => intro _ i hi; simpa using h3 i hi
    | succ t ih =>
      intro ht i hi
      refine (leg_piece hm hq hs0 hY hin (fun i hi => all_get (f := fun i =>
        growRow P N l t Y (S.getD i ⟨[], []⟩) (P.wt.getD i 0)) (h2' t ht) i hi) ht
        (fun z hz ⟨u, hu, hzu⟩ => hZ z hz ⟨l, by simp, u, hu, hzu⟩) hρ hA
        (fun x _ hx i hi hne => hr l (by simp) x hx i hi hne) (by positivity)
        (ih (Nat.le_of_succ_le ht)) i hi).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have e1 : (l.G.take (t + 1)).sum = (l.G.take t).sum + l.G.getD t 0 := by
        rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
        rcases h : l.G[t]? with _ | v <;> simp
      have e2 : Real.exp (2 * ((l.G.take (t + 1)).sum : ℕ) / Y) =
          Real.exp (2 * l.G.getD t 0 / Y) * Real.exp (2 * ((l.G.take t).sum : ℕ) / Y) := by
        rw [← Real.exp_add, e1]; congr 1; push_cast; ring
      have e3 : (1 : ℝ) ≤ Real.exp (2 * ((l.G.take t).sum : ℕ) / Y) :=
        Real.one_le_exp (by positivity)
      rw [e2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have e4 : ρ * (2 * ((t + 1 : ℕ) : ℝ) / l.s) =
          ρ * (2 * t / l.s) + ρ * (2 / l.s) := by push_cast; ring
      rw [e4, ← add_assoc, mul_add _ _ (ρ * (2 / l.s))]
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) e3)
  have h4 := key l.s le_rfl
  have e1 : (-1 : ℝ) + 2 * l.s / l.s = 1 := by field_simp; norm_num
  rwa [e1, List.take_of_length_le hG.le, mul_div_cancel_right₀ _ hsR.ne',
    mul_comm _ (2 : ℝ)] at h4

/-- The segments of the path join, from the point `c / q` to the point `c' / q'`. -/
def chain (c' : P2 ℤ) (q' : ℕ) (L : List Leg) : P2 ℤ → ℕ → Bool := List.rec
  (fun c q => and (decide (c.re * q' = c'.re * q)) (decide (c.im * q' = c'.im * q)))
  (fun l _ ih c q => and (and (decide ((l.a.re - l.b.re) * q = c.re * l.q))
    (decide ((l.a.im - l.b.im) * q = c.im * l.q)))
      (ih ⟨Int.add l.a.re l.b.re, Int.add l.a.im l.b.im⟩ l.q)) L

/-- The sum of the growth. -/
def growthSum (L : List Leg) : ℕ := List.rec 0 (fun l _ ih => Nat.add l.G.sum ih) L

/-- **The step over a path in the disc**, for functions `A` that solve the system up to the error
`ρ`. -/
theorem legs {P : Panel} {S : List RowD} {N Y : ℕ} {Z A A' : ℕ → ℂ → ℂ} {ρ : ℝ} {c' : P2 ℤ}
    {q' : ℕ} (hm : 0 < P.m) (hY : 0 < Y) (hq' : 0 < q') (hρ : 0 ≤ ρ)
    (hA : ∀ i z, HasDerivAt (A i) (A' i z) z) :
    ∀ (L : List Leg) (c : P2 ℤ) (q : ℕ) (e : ℝ), 0 < q → 0 ≤ e →
      (∀ l ∈ L, l.side = true ∧ growTest P S N Y l = true) → chain c' q' L c q = true →
      Solves' P S N L A A' ρ → SolvesOn P S N L Z →
      At P N Z A ((c.re + c.im * Complex.I) / q) e →
        At P N Z A ((c'.re + c'.im * Complex.I) / q')
          (Real.exp (2 * (growthSum L : ℕ) / Y) * (e + 2 * L.length * ρ))
  | [], c, q, e, hq, _, _, hc, _, _, h => by
    have hc' : (decide (c.re * q' = c'.re * q) && decide (c.im * q' = c'.im * q)) = true := hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hqC' : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
    have c1 : (c.re : ℂ) * q' = c'.re * q := by exact_mod_cast hc'.1
    have c2 : (c.im : ℂ) * q' = c'.im * q := by exact_mod_cast hc'.2
    have e1 : ((c.re : ℂ) + c.im * Complex.I) / q = (c'.re + c'.im * Complex.I) / q' := by
      rw [div_eq_div_iff hqC hqC']
      linear_combination c1 + Complex.I * c2
    rw [e1] at h
    simpa [growthSum] using h
  | l :: L, c, q, e, hq, he, ht, hc, hr, hZ, h => by
    have hc' : ((decide ((l.a.re - l.b.re) * q = c.re * l.q) &&
      decide ((l.a.im - l.b.im) * q = c.im * l.q)) &&
        chain c' q' L ⟨l.a.re + l.b.re, l.a.im + l.b.im⟩ l.q) = true := hc
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc'
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc'
    obtain ⟨t1, t2⟩ := ht l (by simp)
    have hlq : 0 < l.q := by
      simp only [Leg.side, Bool.and_eq_true] at t1
      exact Nat.le_of_ble_eq_true t1.1.1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hlq' : (l.q : ℂ) ≠ 0 := by exact_mod_cast hlq.ne'
    have c1' : ((l.a.re : ℂ) - l.b.re) * q = c.re * l.q := by exact_mod_cast c1
    have c2' : ((l.a.im : ℂ) - l.b.im) * q = c.im * l.q := by exact_mod_cast c2
    have e1 : ((c.re : ℂ) + c.im * Complex.I) / q = l.z (-1) := by
      rw [Leg.z, div_eq_div_iff hqC hlq']
      push_cast
      linear_combination -c1' - Complex.I * c2'
    have e2 : l.z 1 = (((l.a.re + l.b.re : ℤ) : ℂ) + ((l.a.im + l.b.im : ℤ) : ℂ) * Complex.I) /
        l.q := by
      rw [Leg.z]; push_cast; ring
    rw [e1] at h
    have h2 := leg hm hY t1 t2 hρ hA (fun l' hl' => hr l' (by
      rw [List.mem_singleton] at hl'; simp [hl'])) (fun z hz ⟨l', hl', hu⟩ => hZ z hz ⟨l', by
      rw [List.mem_singleton] at hl'; simp [hl'], hu⟩) he h
    rw [e2] at h2
    have h3 := legs hm hY hq' hρ hA L ⟨l.a.re + l.b.re, l.a.im + l.b.im⟩ l.q _ hlq (by positivity)
      (fun l' hl' => ht l' (by simp [hl'])) c3 (fun l' hl' => hr l' (by simp [hl']))
      (fun z hz ⟨l', hl', hu⟩ => hZ z hz ⟨l', by simp [hl'], hu⟩) h2
    intro i hi
    refine (h3 i hi).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have g1 : growthSum (l :: L) = l.G.sum + growthSum L := rfl
    have g3 : Real.exp (2 * (growthSum (l :: L) : ℕ) / Y) =
        Real.exp (2 * (growthSum L : ℕ) / Y) * Real.exp (2 * (l.G.sum : ℕ) / Y) := by
      rw [← Real.exp_add, g1]; congr 1; push_cast; ring
    have g4 : (1 : ℝ) ≤ Real.exp (2 * (l.G.sum : ℕ) / Y) := Real.one_le_exp (by positivity)
    rw [g3, mul_assoc (Real.exp _) (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have g5 : (e : ℝ) + 2 * ((l :: L).length : ℕ) * ρ = e + 2 * ρ + 2 * (L.length : ℕ) * ρ := by
      rw [List.length_cons]; push_cast; ring
    rw [g5, mul_add _ (e + 2 * ρ) (2 * (L.length : ℕ) * ρ : ℝ)]
    exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) g4)

end QED.Quadrature.ComplexPanel
end
