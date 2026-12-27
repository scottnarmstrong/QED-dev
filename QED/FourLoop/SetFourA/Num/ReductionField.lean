/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionZero
public import QED.FourLoop.SetFourA.Num.ClosedMoment
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-!
# Divergences on the triangle

The variables `0, 1, 2` stand for the halves of the three squared sides `a, b, c`, the variables
`3, 4` for the coordinates `x, y` in the triangle, and `D = 1 + c x y + a x z + b y z`.

* `integral_div`: the integral of the divergence of `(P, Q) / D ^ n` is the flux through the edges;
* `integral_field`: the integral is zero if `n = 2` and the flux through every edge is odd;
* `integral_base`: the integral of the divergence of `(x - x₀, y - y₀) / D` for a corner
  `(x₀, y₀)` is the one-dimensional integral over the opposite edge.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-! ### The variables -/

/-- The first squared side. -/
def eA : Expr := int 2 * var 0
/-- The second squared side. -/
def eB : Expr := int 2 * var 1
/-- The third squared side. -/
def eC : Expr := int 2 * var 2
/-- The first coordinate. -/
def eX : Expr := var 3
/-- The second coordinate. -/
def eY : Expr := var 4
/-- The third coordinate `1 - x - y`. -/
def eZ : Expr := int 1 - var 3 - var 4
/-- The denominator `1 + c x y + a x z + b y z`. -/
def eD : Expr := int 1 + eC * (eX * eY) + eA * (eX * eZ) + eB * (eY * eZ)
/-- Its derivative in `x`. -/
def eDx : Expr := eC * eY + eA * (int 1 - int 2 * eX - eY) - eB * eY
/-- Its derivative in `y`. -/
def eDy : Expr := eC * eX - eA * eX + eB * (int 1 - eX - int 2 * eY)

/-- The point with the squared sides `a, b, c` and the coordinates `x, y`. -/
noncomputable def point (a b c x y : ℝ) : ℕ → ℝ
  | 0 => a / 2
  | 1 => b / 2
  | 2 => c / 2
  | 3 => x
  | 4 => y
  | _ => 0

/-- `D ^ (n + 1)` times the divergence of `(P, Q) / D ^ n`. -/
def divE (n : ℕ) (P Q : Expr) : Expr :=
  eD * (der 3 P + der 4 Q) - int n * (eDx * P + eDy * Q)

/-- Substitution for the coordinates `x`, `y`. -/
def onEdge (s t : Expr) : Expr → Expr
  | var k => bif k.beq 3 then s else bif k.beq 4 then t else var k
  | int z => int z
  | add a b => add (onEdge s t a) (onEdge s t b)
  | sub a b => sub (onEdge s t a) (onEdge s t b)
  | mul a b => mul (onEdge s t a) (onEdge s t b)
  | pow a n => pow (onEdge s t a) n
  | data s p n => data s p n

/-- The even part of the flux through the edge `x = 0`, in the coordinate `x` on the edge. -/
def fluxX (P : Expr) : Expr := onEdge (int 0) eX P + onEdge (int 0) (int 1 - eX) P

/-- The even part of the flux through the edge `y = 0`. -/
def fluxY (Q : Expr) : Expr := onEdge eX (int 0) Q + onEdge (int 1 - eX) (int 0) Q

/-- The even part of the flux through the edge `x + y = 1`. -/
def fluxZ (P Q : Expr) : Expr :=
  (onEdge eX (int 1 - eX) P + onEdge eX (int 1 - eX) Q) +
    (onEdge (int 1 - eX) eX P + onEdge (int 1 - eX) eX Q)

variable {a b c : ℝ}

@[simp] theorem ev_eA (x y : ℝ) : ev (point a b c x y) eA = a := by
  simp [eA, point, mul_div_cancel₀]
@[simp] theorem ev_eB (x y : ℝ) : ev (point a b c x y) eB = b := by
  simp [eB, point, mul_div_cancel₀]
@[simp] theorem ev_eC (x y : ℝ) : ev (point a b c x y) eC = c := by
  simp [eC, point, mul_div_cancel₀]
@[simp] theorem ev_eX (x y : ℝ) : ev (point a b c x y) eX = x := rfl
@[simp] theorem ev_eY (x y : ℝ) : ev (point a b c x y) eY = y := rfl
@[simp] theorem ev_eZ (x y : ℝ) : ev (point a b c x y) eZ = 1 - x - y := by
  simp [eZ, point]
@[simp] theorem ev_eD (x y : ℝ) : ev (point a b c x y) eD = denA c a b x y := by
  simp [eD, denA]
theorem ev_eDx (x y : ℝ) :
    ev (point a b c x y) eDx = c * y + a * (1 - 2 * x - y) - b * y := by simp [eDx]
theorem ev_eDy (x y : ℝ) :
    ev (point a b c x y) eDy = c * x - a * x + b * (1 - x - 2 * y) := by simp [eDy]

theorem ev_onEdge (s t e : Expr) (x y : ℝ) : ev (point a b c x y) (onEdge s t e) =
    ev (point a b c (ev (point a b c x y) s) (ev (point a b c x y) t)) e := by
  induction e with
  | var k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k + 5 => rfl
  | int z => rfl
  | add a b ha hb => simp only [onEdge, ev, ha, hb]
  | sub a b ha hb => simp only [onEdge, ev, ha, hb]
  | mul a b ha hb => simp only [onEdge, ev, ha, hb]
  | pow a n ha => simp only [onEdge, ev, ha]
  | data s p n => rfl

/-- A bound for the degree in the coordinate `y`. -/
def degY : Expr → ℕ
  | var k => bif k.beq 4 then 1 else 0
  | int _ => 0
  | add a b => max (degY a) (degY b)
  | sub a b => max (degY a) (degY b)
  | mul a b => degY a + degY b
  | pow a n => n * degY a
  | data _ _ _ => 0

open Polynomial in
/-- An expression vanishes if it vanishes at more values of `y` than its degree in `y`. -/
theorem ev_zero_of_points {x y : ℝ} {e : Expr} (n : ℕ) (hn : (degY e).ble n = true)
    (h : ∀ t : ℕ, t ≤ n → ∀ v : ℕ → ℝ, ev v (onEdge eX (int (2 ^ t : ℕ)) e) = 0) :
    ev (point a b c x y) e = 0 := by
  let V : ℕ → ℝ[X] := fun k => bif k.beq 4 then X else C (point a b c x y k)
  have hV (z : ℝ) : (fun k => (evalRingHom z) (V k)) = point a b c x z := by
    funext k
    match k with
    | 0 | 1 | 2 | 3 => simp [V, point]
    | 4 => simp [V, point]
    | k + 5 => simp [V, point]
  have hev (z : ℝ) : (ev V e).eval z = ev (point a b c x z) e := by
    have := map_ev (evalRingHom z) V e
    rwa [hV, coe_evalRingHom] at this
  have hdeg (e : Expr) : (ev V e).natDegree ≤ degY e := by
    induction e with
    | var k =>
      simp only [ev, V, degY]
      cases k.beq 4 <;> simp
    | int z => simp [ev, degY]
    | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
    | sub a b ha hb => exact (natDegree_sub_le _ _).trans (max_le_max ha hb)
    | mul a b ha hb => exact natDegree_mul_le.trans (add_le_add ha hb)
    | pow a n ha => exact natDegree_pow_le.trans (Nat.mul_le_mul_left n ha)
    | data s p n =>
      have : ev V (data s p n) = C (ev (point a b c x y) (data s p n)) := by
        rw [map_ev C]; rfl
      rw [this, natDegree_C]; exact Nat.zero_le _
  have hz : ev V e = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (ι := Fin (n + 1)) (ev V e)
      (f := fun t => ((2 ^ (t : ℕ) : ℕ) : ℝ))
      (fun s t h => Fin.ext (Nat.pow_right_injective le_rfl (Nat.cast_injective (R := ℝ) h)))
      (fun t => ?_) ?_
    · rw [hev]
      have := h t (Nat.lt_succ_iff.1 t.2) (point a b c x y)
      rwa [ev_onEdge, ev_eX, ev_int, Int.cast_natCast] at this
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_iff.2 ((hdeg e).trans (Nat.le_of_ble_eq_true hn))
  rw [← hev, hz, eval_zero]

/-- The exponents with the value `t` for the coordinate `y`. -/
def withY (t : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ := bif k.beq 4 then t else f k

/-- The bounds of the test for all the values `y = 2 ^ t`, `t ≤ n`. -/
noncomputable def boundsY (n : ℕ) (e : Expr) (l : List ℕ) : Bool :=
  (List.range 4).all fun j => (bound (withY n (corner l j)) e).blt (2 ^ l.getD j 0)

/-- The value of the test at `y = 2 ^ t`. -/
noncomputable def valueY (t : ℕ) (e : Expr) (l : List ℕ) : Bool :=
  (run (withY t (corner l 4)) e).ble 1

/-- **The test at `n + 1` values of `y`.** -/
theorem ev_zero_of_tests {x y : ℝ} {e : Expr} {l : List ℕ} (hl : l.length = 4) (n : ℕ)
    (h1 : varsBelow 5 e = true) (hn : (degY e).ble n = true) (h2 : boundsY n e l = true)
    (h3 : ∀ t ≤ n, valueY t e l = true) : ev (point a b c x y) e = 0 := by
  have hvars (t : ℕ) (e : Expr) (h : varsBelow 5 e = true) :
      varsBelow 4 (onEdge eX (int (2 ^ t : ℕ)) e) = true := by
    induction e with
    | var k =>
      have : k < 5 := by simpa [varsBelow] using h
      interval_cases k <;> rfl
    | int z => rfl
    | add a b ha hb =>
      simp only [varsBelow, onEdge, Bool.and_eq_true] at h ⊢; exact ⟨ha h.1, hb h.2⟩
    | sub a b ha hb =>
      simp only [varsBelow, onEdge, Bool.and_eq_true] at h ⊢; exact ⟨ha h.1, hb h.2⟩
    | mul a b ha hb =>
      simp only [varsBelow, onEdge, Bool.and_eq_true] at h ⊢; exact ⟨ha h.1, hb h.2⟩
    | pow a n ha => exact ha h
    | data s p n => rfl
  have hbound (t : ℕ) (f : ℕ → ℕ) (e : Expr) :
      bound f (onEdge eX (int (2 ^ t : ℕ)) e) = bound (withY t f) e := by
    induction e with
    | var k =>
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | 4 => exact Int.natAbs_natCast _
      | k + 5 => rfl
    | int z => rfl
    | add a b ha hb => simp only [onEdge, bound, ha, hb]
    | sub a b ha hb => simp only [onEdge, bound, ha, hb]
    | mul a b ha hb => simp only [onEdge, bound, ha, hb]
    | pow a n ha => simp only [onEdge, bound, ha]
    | data s p n => rfl
  have hev (t : ℕ) (f : ℕ → ℕ) (e : Expr) :
      ev (fun k => ((2 ^ f k : ℕ) : ℤ)) (onEdge eX (int (2 ^ t : ℕ)) e) =
        ev (fun k => ((2 ^ withY t f k : ℕ) : ℤ)) e := by
    induction e with
    | var k =>
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | 4 => simp [onEdge, ev, withY]
      | k + 5 => rfl
    | int z => rfl
    | add a b ha hb => simp only [onEdge, ev, ha, hb]
    | sub a b ha hb => simp only [onEdge, ev, ha, hb]
    | mul a b ha hb => simp only [onEdge, ev, ha, hb]
    | pow a n ha => simp only [onEdge, ev, ha]
    | data s p n => rfl
  simp only [boundsY, List.all_eq_true, List.mem_range, Nat.blt_eq] at h2
  refine ev_zero_of_points n hn fun t ht v => ?_
  refine ev_zero_of_value (l := l) (by rw [hl]; exact hvars t e h1) (fun j hj => ?_) ?_ v
  · rw [hbound]
    refine (bound_mono (fun k => ?_) e).trans_lt (h2 j (hl ▸ hj))
    rw [withY, withY]
    cases k.beq 4
    exacts [le_rfl, ht]
  · rw [hl, hev]
    exact ev_of_run (h3 t ht)

theorem update_x (x y t : ℝ) : Function.update (point a b c x y) 3 t = point a b c t y := by
  funext k
  match k with
  | 0 | 1 | 2 | 4 => rfl
  | 3 => simp [point]
  | k + 5 => rfl

theorem update_y (x y t : ℝ) : Function.update (point a b c x y) 4 t = point a b c x t := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | 4 => simp [point]
  | k + 5 => rfl

theorem hasDerivAt_x (e : Expr) (x y : ℝ) : HasDerivAt (fun x => ev (point a b c x y) e)
    (ev (point a b c x y) (der 3 e)) x := by
  simpa only [update_x] using hasDerivAt_ev (k := 3) (by norm_num) (point a b c x y) x e

theorem hasDerivAt_y (e : Expr) (x y : ℝ) : HasDerivAt (fun y => ev (point a b c x y) e)
    (ev (point a b c x y) (der 4 e)) y := by
  simpa only [update_y] using hasDerivAt_ev (k := 4) (by norm_num) (point a b c x y) y e

theorem continuous_ev (e : Expr) : Continuous fun p : ℝ × ℝ => ev (point a b c p.1 p.2) e := by
  induction e with
  | var k =>
    match k with
    | 0 => exact continuous_const (y := a / 2)
    | 1 => exact continuous_const (y := b / 2)
    | 2 => exact continuous_const (y := c / 2)
    | 3 => exact continuous_fst
    | 4 => exact continuous_snd
    | k + 5 => exact continuous_const (y := (0 : ℝ))
  | int z => exact continuous_const (y := (z : ℝ))
  | add a b ha hb => exact Continuous.add ha hb
  | sub a b ha hb => exact Continuous.sub ha hb
  | mul a b ha hb => exact Continuous.mul ha hb
  | pow a n ha => exact Continuous.pow ha n
  | data s p n =>
    exact continuous_const (y := ev (point a b c 0 0) (data s p n))

theorem hasDerivAt_D_x (x y : ℝ) : HasDerivAt (fun x => denA c a b x y)
    (ev (point a b c x y) eDx) x := by
  have h := hasDerivAt_x (a := a) (b := b) (c := c) eD x y
  simp only [ev_eD] at h
  refine h.congr_deriv ?_
  have : isZero (der 3 eD - eDx) [8, 40, 200, 1000, 5000] = true := by decide +kernel
  have := ev_eq_zero this (point a b c x y)
  rwa [ev_sub, sub_eq_zero] at this

theorem hasDerivAt_D_y (x y : ℝ) : HasDerivAt (fun y => denA c a b x y)
    (ev (point a b c x y) eDy) y := by
  have h := hasDerivAt_y (a := a) (b := b) (c := c) eD x y
  simp only [ev_eD] at h
  refine h.congr_deriv ?_
  have : isZero (der 4 eD - eDy) [8, 40, 200, 1000, 5000] = true := by decide +kernel
  have := ev_eq_zero this (point a b c x y)
  rwa [ev_sub, sub_eq_zero] at this

/-! ### The divergence -/

theorem D_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y ≤ 1) : 0 < denA c a b x y :=
  one_pos.trans_le (denA_ge_one hc ha hb hx hy h)

private theorem quotient_deriv {f g : ℝ → ℝ} {f' g' t : ℝ} (n : ℕ) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (h : g t ≠ 0) :
    HasDerivAt (fun t => f t / g t ^ n) ((g t * f' - n * (g' * f t)) / g t ^ (n + 1)) t := by
  refine (hf.fun_div (hg.fun_pow n) (pow_ne_zero n h)).congr_deriv ?_
  cases n with
  | zero => simp; field_simp
  | succ n =>
    have h1 := pow_ne_zero n h
    rw [Nat.add_sub_cancel, pow_succ (g t) (n + 1), pow_succ (g t) n]
    field_simp

/-- The integral of a polynomial over a power of `D` exists. -/
theorem integrableOn_ev (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : Expr) (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => ev (point a b c p.1 p.2) e / denA c a b p.1 p.2 ^ n) tri :=
  integrableOn_div_denA hc ha hb (continuous_ev e) n

/-- **The theorem of the divergence** for `(P, Q) / D ^ n` on the triangle. -/
theorem integral_div (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (P Q : Expr) (n : ℕ) :
    ∫ p in tri, ev (point a b c p.1 p.2) (divE n P Q) / denA c a b p.1 p.2 ^ (n + 1) =
      (∫ y in (0 : ℝ)..1, (ev (point a b c (1 - y) y) P / denA c a b (1 - y) y ^ n -
        ev (point a b c 0 y) P / denA c a b 0 y ^ n)) +
      ∫ x in (0 : ℝ)..1, (ev (point a b c x (1 - x)) Q / denA c a b x (1 - x) ^ n -
        ev (point a b c x 0) Q / denA c a b x 0 ^ n) := by
  have iP := integrableOn_ev ha hb hc (eD * der 3 P - int n * (eDx * P)) (n + 1)
  have iQ := integrableOn_ev ha hb hc (eD * der 4 Q - int n * (eDy * Q)) (n + 1)
  have cD (n : ℕ) : Continuous fun p : ℝ × ℝ => denA c a b p.1 p.2 ^ n :=
    continuous_denA_pair.pow n
  have eP := setIntegral_tri_dx
    (V := fun x y => ev (point a b c x y) P / denA c a b x y ^ n)
    (V' := fun x y => ev (point a b c x y) (eD * der 3 P - int n * (eDx * P)) /
      denA c a b x y ^ (n + 1))
    (fun y hy => ContinuousOn.div
      ((continuous_ev P).comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn
      ((cD n).comp (by fun_prop : Continuous fun x : ℝ => (x, y))).continuousOn
      fun x hx => pow_ne_zero n (D_pos ha hb hc hx.1 hy.1.le (by linarith [hx.2])).ne')
    (fun y hy x hx => (quotient_deriv n (hasDerivAt_x P x y) (hasDerivAt_D_x x y)
      (D_pos ha hb hc hx.1.le hy.1.le (by linarith [hx.2])).ne').congr_deriv (by simp)) iP
  have eQ := setIntegral_tri_dy
    (V := fun x y => ev (point a b c x y) Q / denA c a b x y ^ n)
    (V' := fun x y => ev (point a b c x y) (eD * der 4 Q - int n * (eDy * Q)) /
      denA c a b x y ^ (n + 1))
    (fun x hx => ContinuousOn.div
      ((continuous_ev Q).comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn
      ((cD n).comp (by fun_prop : Continuous fun y : ℝ => (x, y))).continuousOn
      fun y hy => pow_ne_zero n (D_pos ha hb hc hx.1.le hy.1 (by linarith [hy.2])).ne')
    (fun x hx y hy => (quotient_deriv n (hasDerivAt_y Q x y) (hasDerivAt_D_y x y)
      (D_pos ha hb hc hx.1.le hy.1.le (by linarith [hy.2])).ne').congr_deriv (by simp)) iQ
  rw [← eP, ← eQ, ← integral_add iP iQ]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [divE, ev_sub, ev_mul, ev_add, ev_int]
  ring

/-! ### The fields without flux -/

/-- A continuous function on an edge, divided by `D ^ n`. -/
theorem edge_integrable (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : Expr) (n : ℕ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, 0 ≤ f t ∧ 0 ≤ g t ∧ f t + g t ≤ 1) :
    IntervalIntegrable (fun t => ev (point a b c (f t) (g t)) e / denA c a b (f t) (g t) ^ n)
      volume 0 1 :=
  (ContinuousOn.div ((continuous_ev e).comp (hf.prodMk hg)).continuousOn
    ((continuous_denA_pair.pow n).comp (hf.prodMk hg)).continuousOn
    fun t ht => pow_ne_zero n (D_pos ha hb hc (h t ht).1 (h t ht).2.1 (h t ht).2.2).ne')
    |>.intervalIntegrable

private theorem integral_odd {f : ℝ → ℝ}
    (h : ∀ t, f t + f (1 - t) = 0) : ∫ t in (0 : ℝ)..1, f t = 0 := by
  have h1 : ∫ t in (0 : ℝ)..1, f (1 - t) = ∫ t in (0 : ℝ)..1, f t := by
    simp [intervalIntegral.integral_comp_sub_left (fun t => f t) (1 : ℝ)]
  have h2 : ∫ t in (0 : ℝ)..1, f (1 - t) = -∫ t in (0 : ℝ)..1, f t := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by linarith [h t]
  linarith

private theorem mem_unit {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : 0 ≤ t ∧ 0 ≤ 1 - t := by
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨ht.1, by linarith [ht.2]⟩

/-- **A field without flux.** The integral of the divergence of `(P, Q) / D ^ n` is zero if the
even parts of the fluxes vanish. -/
theorem integral_field (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {P Q : Expr} (n : ℕ)
    (hX : ∀ v : ℕ → ℝ, ev v (fluxX P) = 0) (hY : ∀ v : ℕ → ℝ, ev v (fluxY Q) = 0)
    (hZ : ∀ v : ℕ → ℝ, ev v (fluxZ P Q) = 0) :
    ∫ p in tri, ev (point a b c p.1 p.2) (divE n P Q) / denA c a b p.1 p.2 ^ (n + 1) = 0 := by
  have cont (e : Expr) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (h : ∀ t ∈ uIcc (0 : ℝ) 1, 0 ≤ f t ∧ 0 ≤ g t ∧ f t + g t ≤ 1) :=
    edge_integrable ha hb hc e n hf hg h
  have i1 := cont P (fun t => 1 - t) (fun t => t) (by fun_prop) (by fun_prop) fun t ht =>
    ⟨(mem_unit ht).2, (mem_unit ht).1, by simp⟩
  have i2 := cont P (fun _ => 0) (fun t => t) (by fun_prop) (by fun_prop) fun t ht =>
    ⟨le_rfl, (mem_unit ht).1, by linarith [(mem_unit ht).2]⟩
  have i3 := cont Q (fun t => t) (fun t => 1 - t) (by fun_prop) (by fun_prop) fun t ht =>
    ⟨(mem_unit ht).1, (mem_unit ht).2, by simp⟩
  have i4 := cont Q (fun t => t) (fun _ => 0) (by fun_prop) (by fun_prop) fun t ht =>
    ⟨(mem_unit ht).1, le_rfl, by linarith [(mem_unit ht).2]⟩
  have i5 := cont P (fun t => t) (fun t => 1 - t) (by fun_prop) (by fun_prop) fun t ht =>
    ⟨(mem_unit ht).1, (mem_unit ht).2, by simp⟩
  rw [integral_div ha hb hc, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_sub i3 i4]
  have z2 := integral_odd (f := fun t => ev (point a b c 0 t) P / denA c a b 0 t ^ n) fun t => by
    have h := hX (point a b c t 0)
    simp only [fluxX, ev_add, ev_onEdge, ev_sub, ev_int, ev_eX, Int.cast_zero, Int.cast_one] at h
    have e : denA c a b 0 (1 - t) = denA c a b 0 t := by simp only [denA]; ring
    rw [e, ← add_div, h, zero_div]
  have z4 := integral_odd (f := fun t => ev (point a b c t 0) Q / denA c a b t 0 ^ n) fun t => by
    have h := hY (point a b c t 0)
    simp only [fluxY, ev_add, ev_onEdge, ev_sub, ev_int, ev_eX, Int.cast_zero, Int.cast_one] at h
    have e : denA c a b (1 - t) 0 = denA c a b t 0 := by simp only [denA]; ring
    rw [e, ← add_div, h, zero_div]
  have r1 : ∫ t in (0 : ℝ)..1, ev (point a b c (1 - t) t) P / denA c a b (1 - t) t ^ n =
      ∫ t in (0 : ℝ)..1, ev (point a b c t (1 - t)) P / denA c a b t (1 - t) ^ n := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => ev (point a b c t (1 - t)) P / denA c a b t (1 - t) ^ n) (1 : ℝ)
    simpa using this
  have z5 := integral_odd (f := fun t => ev (point a b c t (1 - t)) P /
      denA c a b t (1 - t) ^ n +
        ev (point a b c t (1 - t)) Q / denA c a b t (1 - t) ^ n) fun t => by
    have h := hZ (point a b c t 0)
    simp only [fluxZ, ev_add, ev_onEdge, ev_sub, ev_int, ev_eX, Int.cast_one] at h
    have e : denA c a b (1 - t) t = denA c a b t (1 - t) := by simp only [denA]; ring
    simp only [sub_sub_cancel]
    rw [e, ← add_div, ← add_div, ← add_div, h, zero_div]
  have z6 := intervalIntegral.integral_add i5 i3
  rw [z2, z4, r1]
  linarith

/-! ### The basic integrals -/

/-- `D ^ 2` times the divergence of `(x - s, y - t) / D`. -/
def baseE (s t : ℤ) : Expr := divE 1 (eX - int s) (eY - int t)

/-- The numerators over `D ^ 3` of the five basic integrals. -/
def baseSum (m₀ m₁ m₂ m₃ m₄ : Expr) : Expr :=
  m₀ * eD ^ 2 + eD * (m₁ * baseE 0 1 + m₂ * baseE 1 0 + m₃ * baseE 0 0) + m₄ * (int 2 * eD ^ 3)

theorem integral_base (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ p in tri, ev (point a b c p.1 p.2) (baseE 0 1) / denA c a b p.1 p.2 ^ 2 = edgeInt a) ∧
    (∫ p in tri, ev (point a b c p.1 p.2) (baseE 1 0) / denA c a b p.1 p.2 ^ 2 = edgeInt b) ∧
    ∫ p in tri, ev (point a b c p.1 p.2) (baseE 0 0) / denA c a b p.1 p.2 ^ 2 = edgeInt c := by
  have hf (f g : ℝ → ℝ) (h : ∀ t, f t = g t) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, g t := by rw [funext h]
  have hi (s : ℝ) (hs : 0 ≤ s) (k : ℝ → ℝ) (hk : Continuous k) :
      IntervalIntegrable (fun t => k t / (1 + s * (t * (1 - t)))) volume 0 1 := by
    refine (ContinuousOn.div hk.continuousOn (by fun_prop) fun t ht => ?_).intervalIntegrable
    have := mul_nonneg hs (mul_nonneg (mem_unit ht).1 (mem_unit ht).2)
    exact (by linarith : 0 < 1 + s * (t * (1 - t))).ne'
  have i1 : IntervalIntegrable (fun t => t / (1 + c * (t * (1 - t)))) volume 0 1 :=
    hi c hc (fun t => t) (by fun_prop)
  have i2 : IntervalIntegrable (fun t => (1 - t) / (1 + c * (t * (1 - t)))) volume 0 1 :=
    hi c hc (fun t => 1 - t) (by fun_prop)
  have i3 (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable (fun t => 1 / (1 + s * (t * (1 - t))))
    volume 0 1 := hi s hs (fun _ => 1) (by fun_prop)
  have sym : ∫ t in (0 : ℝ)..1, (1 - t) / (1 + c * (t * (1 - t))) =
      ∫ t in (0 : ℝ)..1, t / (1 + c * (t * (1 - t))) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => t / (1 + c * (t * (1 - t)))) (1 : ℝ)
    simp only [sub_sub_cancel, sub_self, sub_zero] at h
    rw [← h]
    exact hf _ _ fun t => by rw [mul_comm t]
  have sum : (∫ t in (0 : ℝ)..1, t / (1 + c * (t * (1 - t)))) +
      ∫ t in (0 : ℝ)..1, (1 - t) / (1 + c * (t * (1 - t))) = edgeInt c := by
    rw [← intervalIntegral.integral_add i1 i2, edgeInt]
    exact hf _ _ fun t => by ring
  have d1 (t : ℝ) : denA c a b (1 - t) t = 1 + c * (t * (1 - t)) := by simp only [denA]; ring
  have d2 (t : ℝ) : denA c a b t (1 - t) = 1 + c * (t * (1 - t)) := by simp only [denA]; ring
  have d3 (t : ℝ) : denA c a b t 0 = 1 + a * (t * (1 - t)) := by simp only [denA]; ring
  have d4 (t : ℝ) : denA c a b 0 t = 1 + b * (t * (1 - t)) := by simp only [denA]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [baseE, integral_div ha hb hc] <;>
    simp only [ev_sub, ev_eX, ev_eY, ev_int, Int.cast_zero, Int.cast_one, pow_one, d1, d2, d3, d4]
  · refine (congrArg₂ (· + ·) (hf _
      (fun t => (1 - t) / (1 + c * (t * (1 - t)))) fun t => by ring) (hf _
      (fun t => 1 / (1 + a * (t * (1 - t))) - t / (1 + c * (t * (1 - t))))
      fun t => by ring)).trans ?_
    simp only [intervalIntegral.integral_sub (i3 a ha) i1, sym, edgeInt]; ring
  · refine (congrArg₂ (· + ·) (hf _
      (fun t => 1 / (1 + b * (t * (1 - t))) - t / (1 + c * (t * (1 - t))))
      fun t => by ring) (hf _
      (fun t => (1 - t) / (1 + c * (t * (1 - t)))) fun t => by ring)).trans ?_
    simp only [intervalIntegral.integral_sub (i3 b hb) i1, sym, edgeInt]; ring
  · refine (congrArg₂ (· + ·) (hf _
      (fun t => (1 - t) / (1 + c * (t * (1 - t)))) fun t => by ring) (hf _
      (fun t => (1 - t) / (1 + c * (t * (1 - t)))) fun t => by ring)).trans ?_
    simp only [← sum, sym]

end QED.FourLoop.SetFourA.Num.Reduction

end
