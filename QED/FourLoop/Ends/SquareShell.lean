/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.SquareValue
import all QED.FourLoop.Ends.Circuits
import all QED.FourLoop.Ends.CommonBound
import all QED.FourLoop.Ends.ShellRate

/-!
# The mass shell for a label with a squared numerator

* `isLim_square_integral`: the limit of a label that passes the check is the integral at `d = 4`;
* `exists_shell_rate_square` gives the joint limits, analyticity for `t > 0` and bounds of order
  `t ^ (up / den)` on `0 < t < 1` for the change from the shell value and each positive
  Euler derivative.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- The power check gives the convergence conditions for every choice of lines in the
circuits. -/
private theorem square_conv {P : Prob} {k R κ : ℕ} {e : Lab}
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (ha : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = ((P.sec k).var i).u.getD P.L 0 ^ 2)
    (hc : (e.cert (P.sec k) P.L κ).ok P.L R = true) :
    let c := e.cert (P.sec k) P.L κ
    let f := lineEmb (P.sec k) κ
    ∀ (g : Fin c.cs.length → Fin (selected (P.sec k) κ).length) (a : Option _),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, a = some i → IsElectron (P.vecs k ∘ f) i) →
      Conv0 P k f (c.pow _ g a) := by
  intro c f g a hg hel
  have flags : ∀ i : Fin (selected (P.sec k) κ).length,
      ((c.ls.map (·.hv)).getD i false = true ↔
        IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f) i) ∧
      ((c.ls.map (·.el)).getD i false = true ↔ IsElectron (P.vecs k ∘ f) i) := by
    intro i
    dsimp only [c, f]
    simp only [cert_lines, List.map_ofFn, getD_ofFn, IsHeavy, IsElectron, Function.comp_apply,
      Prob.vecs, Var.vec, Fin.val_last, Prob.masses_eq, mul_zero, add_zero, Bool.not_eq_true',
      decide_eq_false_iff_not, Int.cast_eq_zero]
    constructor
    · let v := (P.sec k).var (lineEmb (P.sec k) κ i)
      change (decide (v.u.getD P.L 0 = 0) && !decide (v.a = 0)) = true ↔
        v.u.getD P.L 0 = 0 ∧ 0 < (v.a : ℝ)
      have hav : v.a = v.u.getD P.L 0 ^ 2 := ha _
      by_cases h : v.u.getD P.L 0 = 0
      · have hv : v.a = 0 := by rw [hav, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        simp only [h, hv, decide_true, Bool.not_true, Bool.and_false, Int.cast_zero, lt_irrefl,
          and_false, Bool.false_eq_true]
      · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, false_and]
    · simp only [ne_eq, Int.cast_eq_zero]
  have h := bounds_of_ok P.L (P.sec k).N _ (loopPart (P.vecs k)) (P.bases k) R c f
    (IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f)) (IsElectron (P.vecs k ∘ f))
    (fun _ h => exists_base_of_mem h) hr hc
    (by
      dsimp only [c, f]
      rw [cert_lines, List.map_ofFn]
      rfl)
    (fun i => (flags i).1) (fun i => (flags i).2) g a hg hel
  exact ⟨h.1, h.2⟩

/-- The lines of a label that passes the checks have a choice of independent lines. -/
private theorem square_base {P : Prob} {k R κ b : ℕ} {e : Lab}
    (hlines : squareLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : (e.cert (P.sec k) P.L κ).ok P.L R = true) :
    ∃ q, IsBase (loopPart (P.vecs k ∘ lineEmb (P.sec k) κ)) q :=
  base_of_choices (fun _ ha => (cert_circuit hc ha).2)
    (square_conv hr (fun i => (squareLines_line hlines i).2) hc)

/-- The product with the denominator `2 den` is the square root of the one with `den`. -/
private theorem circ_sq {m N : ℕ} (f : Fin m ↪ Fin N) (den : ℕ) (cs : List (ℕ × ℕ))
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) :
    circ f (2 * den) cs x ^ 2 = circ f den cs x := by
  induction cs with
  | nil => simp [circ]
  | cons a cs ih =>
    simp only [circ, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_pow, ih]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (invSum_nonneg f _ hx)]
    congr 1
    rcases eq_or_ne den 0 with h | h
    · simp [h]
    · push_cast
      field_simp

/-- The bound of the product of the pairings of the two forms by the circuits, and of the values
of the forms at the centre by the pairings. -/
private theorem square_pairings {L m N den : ℕ} (u : Fin m → Fin (L + 1) → ℝ) (f : Fin m ↪ Fin N)
    (cv cw : List (ℕ × ℕ)) (v w : Fin (L + 1) → ℝ) (hden : 0 < den)
    (hv : 2 * wt cv = 2 * den) (hw : 2 * wt cw = 2 * den)
    (hcv : ∀ e ∈ cv, ∃ a, IsCirc u f v a e.2) (hcw : ∀ e ∈ cw, ∃ a, IsCirc u f w a e.2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → (loopBlock (lineQ u x)).PosDef →
      (√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) ^ 2 ≤
        K * circ f den (cv ++ cw) x := by
  obtain ⟨Kv, hKv, hvb⟩ := sqrt_loop_le_circ u f (2 * den) cv v (by omega) hv hcv
  obtain ⟨Kw, hKw, hwb⟩ := sqrt_loop_le_circ u f (2 * den) cw w (by omega) hw hcw
  refine ⟨(Kv * Kw) ^ 2, sq_nonneg _, fun x hx hp => ?_⟩
  have h : √(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w) ≤
      (Kv * Kw) * circ f (2 * den) (cv ++ cw) x := by
    calc
      _ ≤ (Kv * circ f (2 * den) cv x) * (Kw * circ f (2 * den) cw x) :=
        mul_le_mul (hvb x hx hp) (hwb x hx hp) (Real.sqrt_nonneg _)
          (mul_nonneg hKv (circ_nonneg f _ cv hx))
      _ = _ := by rw [circ_append]; ring
  refine (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2).trans_eq ?_
  rw [mul_pow, circ_sq f den _ hx]

/-- The bound for the squared numerator when `|d| ≤ 5`, in terms of the pairing norms `V`, `W`
and the mass `S` above the Schur complement. -/
private theorem abs_factor_le {p q r r' a b V W S d s M : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hS : 0 ≤ S) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hp : p ≤ V ^ 2) (hq : q ≤ W ^ 2)
    (hr : |r| ≤ V * W) (hr' : |r'| ≤ V * W) (ha : a ^ 2 ≤ V ^ 2 * S) (hb : b ^ 2 ≤ W ^ 2 * S)
    (hd : |d| ≤ 5) (hs : |s| ≤ M) :
    |(0 + d / 2 * r + s * (a * b)) ^ 2 +
        (d / 4 * (p * q + r * r) + s / 2 * ((p * b + r * a) * b + a * (r' * b + q * a)))| ≤
      (M + 4) ^ 2 * ((V * W) ^ 2 * (1 + S) ^ 2) := by
  have hVW : 0 ≤ V * W := mul_nonneg hV hW
  have hM : 0 ≤ M := (abs_nonneg _).trans hs
  have hab : |a * b| ≤ V * W * S := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hVW hS)
    calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
      _ ≤ (V ^ 2 * S) * (W ^ 2 * S) := mul_le_mul ha hb (sq_nonneg _) (by positivity)
      _ = (V * W * S) ^ 2 := by ring
  have h₁ : |0 + d / 2 * r + s * (a * b)| ≤ V * W * (5 / 2 + M * S) := by
    rw [zero_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have e₁ := mul_le_mul (div_le_div_of_nonneg_right hd (two_pos (α := ℝ)).le) hr (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have e₂ := mul_le_mul hs hab (abs_nonneg _) hM
    linarith
  have h₁' : |(0 + d / 2 * r + s * (a * b)) ^ 2| ≤ (V * W * (5 / 2 + M * S)) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂ : p * q ≤ (V * W) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul hp hq hq₀ (sq_nonneg _)
  have h₃ : |p * q + r * r| ≤ 2 * (V * W) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hp₀ hq₀), abs_mul]
    have := mul_le_mul hr hr (abs_nonneg _) hVW
    nlinarith only [this, h₂]
  have h₄ : p * b ^ 2 ≤ (V * W) ^ 2 * S :=
    (mul_le_mul hp hb (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h₅ : q * a ^ 2 ≤ (V * W) ^ 2 * S :=
    (mul_le_mul hq ha (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have h₆ : |(r + r') * (a * b)| ≤ 2 * ((V * W) ^ 2 * S) := by
    rw [abs_mul]
    refine (mul_le_mul ((abs_add_le _ _).trans (add_le_add hr hr')) hab (abs_nonneg _)
      (add_nonneg hVW hVW)).trans_eq ?_
    ring
  have h₇ : |(p * b + r * a) * b + a * (r' * b + q * a)| ≤ 4 * ((V * W) ^ 2 * S) := by
    rw [show (p * b + r * a) * b + a * (r' * b + q * a) =
      (p * b ^ 2 + q * a ^ 2) + (r + r') * (a * b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hp₀ (sq_nonneg _)) (mul_nonneg hq₀ (sq_nonneg _)))]
    linarith
  have h₈ : |d / 4 * (p * q + r * r)| ≤ 5 / 4 * (2 * (V * W) ^ 2) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul (div_le_div_of_nonneg_right hd (by norm_num)) h₃ (abs_nonneg _)
      (by norm_num)
  have h₉ : |s / 2 * ((p * b + r * a) * b + a * (r' * b + q * a))| ≤
      M / 2 * (4 * ((V * W) ^ 2 * S)) := by
    rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right hs two_pos.le) h₇ (abs_nonneg _)
      (div_nonneg hM two_pos.le)
  refine (abs_add_le _ _).trans ((add_le_add h₁' ((abs_add_le _ _).trans
    (add_le_add h₈ h₉))).trans ?_)
  have hpoly : (5 / 2 + M * S) ^ 2 + (5 / 2 + 2 * (M * S)) ≤ (M + 4) ^ 2 * (1 + S) ^ 2 := by
    have hMS := mul_nonneg hM hS
    nlinarith only [hM, hS, hMS, mul_nonneg hMS hS, mul_nonneg hM hMS, mul_nonneg hM hM,
      sq_nonneg S, mul_nonneg (mul_nonneg hM hS) hS]
  calc _ = (V * W) ^ 2 * ((5 / 2 + M * S) ^ 2 + (5 / 2 + 2 * (M * S))) := by ring
    _ ≤ (V * W) ^ 2 * ((M + 4) ^ 2 * (1 + S) ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
    _ = _ := by ring

/-- Half of the exponential decay absorbs the square of the linear mass factor. -/
private theorem square_decay_le {S : ℝ} (hS : 0 ≤ S) :
    (1 + S) ^ 2 * Real.exp (-S) ≤ 16 * Real.exp (-(1 / 2 * S)) := by
  have he := Real.add_one_le_exp (S / 4)
  have hlin : 1 + S ≤ 4 * Real.exp (S / 4) := by linarith
  calc
    _ ≤ (4 * Real.exp (S / 4)) ^ 2 * Real.exp (-S) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlin 2) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 1
      · norm_num
      · congr 1
        push_cast
        ring

/-- **The integrable bound** near `d = 4`: the weights of the lines, the factor
`1 + mass ^ (up / den)`, the squared pairing norms and the gap, with the exponential of the gap. -/
private theorem square_majorant {L : ℕ} {secs : List Sec} {k K : ℕ} {D : ℤ} {R κ bn : ℕ}
    {e : Lab} (hF : Fam L secs k K D R κ)
    (hlines : squareLines ((⟨L, 0, -1, secs⟩ : Prob).sec k) L κ bn = true)
    (hcv : circOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L (2 * e.den)
      (((⟨L, 0, -1, secs⟩ : Prob).sec k).var bn).u e.cv = true)
    (hcw : circOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L (2 * e.den)
      (((⟨L, 0, -1, secs⟩ : Prob).sec k).var bn).v e.cw = true)
    (hc : (e.cert ((⟨L, 0, -1, secs⟩ : Prob).sec k) L κ).ok L R = true) :
    let P : Prob := ⟨L, 0, -1, secs⟩
    let f := lineEmb (P.sec k) κ
    let p := fun i => dgt κ (f i) - 6
    let u := P.vecs k ∘ f
    let v := toVec P.L ((P.sec k).var bn).u
    let w := toVec P.L ((P.sec k).var bn).v
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : (Fin (selected (P.sec k) κ).length → ℝ) → ℝ,
      IntegrableOn h (orth _) ∧ ∀ d : ℝ, |d - 4| ≤ δ → ∀ x ∈ orth _,
        (∏ i, x i ^ (p i - 1)) * (loopBlock (lineQ u x)).det ^ (-(d / 2)) *
            (1 + mass u x ^ ((e.up : ℝ) / e.den)) *
            ((√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) ^ 2 *
              (1 + (mass u x - schur (lineQ u x))) ^ 2) *
            Real.exp (-(mass u x - schur (lineQ u x))) ≤ h x := by
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  have hs : P₀.Shell k 0 D := hF.shell
  have hb0 : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0 := hF.b
  obtain ⟨_, _, _, _, _, hu_b, hv_b⟩ := squareLines_num hlines
  change (e.cert (P.sec k) P.L κ).ok P.L R = true at hc
  change squareLines (P.sec k) P.L κ bn = true at hlines
  intro _ f p u v w
  let c := e.cert (P.sec k) L κ
  have hden : 0 < c.den := by
    have h := hc
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.1
  have hm : ∀ a ∈ c.cs, ∃ i, a.2.testBit (f i) = true := fun _ ha => (cert_circuit hc ha).2
  have hline_a : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).a = ((P.sec k).var i).u.getD P.L 0 ^ 2 :=
    fun i => (squareLines_line hlines i).2
  have hconv := square_conv (P := P₀) hF.rank hline_a hc
  have hbase := square_base (P := P₀) hlines hF.rank hc
  have hp1 (i : Fin (selected (P.sec k) κ).length) : 1 ≤ p i := by
    have hi : 6 < dgt κ (f i) := (selected_iff _).1 ⟨i, rfl⟩
    dsimp only [p]
    omega
  have hpow (i : Fin (selected (P.sec k) κ).length) : (c.ls.map (·.nu)).getD i 0 = c.den * p i := by
    dsimp only [c]
    rw [cert_lines, List.map_ofFn, getD_ofFn]
    rfl
  have hbL (i : Fin (P.sec k).N) : ((P.sec k).var i).b = 0 := hb0 ((P.sec k).lines i)
  have hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true := fun i => hs.shell.line (f i)
  have hma : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2 :=
    fun i => hline_a (f i)
  -- the circuits
  have hcv' := checked_circuits (P := P) f (show circOk (P.sec k) P.L (2 * e.den)
      ((P.sec k).var bn).u e.cv = true from hcv) fun a ha =>
    (cert_circuit hc (List.mem_append_left _ ha)).1
  have hcw' := checked_circuits (P := P) f (show circOk (P.sec k) P.L (2 * e.den)
      ((P.sec k).var bn).v e.cw = true from hcw) fun a ha =>
    (cert_circuit hc (List.mem_append_right _ ha)).1
  obtain ⟨Kc, hKc, hpair⟩ := square_pairings u f (masks e.cv) (masks e.cw) v w
    (show 0 < e.den from hden) hcv'.1 hcw'.1 hcv'.2 hcw'.2
  have hv₀ : v (Fin.last P.L) = 0 := by
    simpa only [v, toVec, Fin.val_last, Int.cast_eq_zero] using hu_b
  have hw₀ : w (Fin.last P.L) = 0 := by
    simpa only [w, toVec, Fin.val_last, Int.cast_eq_zero] using hv_b
  have hgeo : ∀ x ∈ orth (Fin (selected (P.sec k) κ).length),
      (loopBlock (lineQ u x)).PosDef ∧ 0 ≤ schur (lineQ u x) ∧
        0 ≤ mass u x - schur (lineQ u x) :=
    fun x hx => label_geometry (P := P₀) f hs hbase x hx
  -- the common bound
  obtain ⟨δ, hδ, h, hh, hbound⟩ :=
    exists_common_bound P₀ k _ D f p c (1 / 2) (by norm_num) hs hbL hden hp1 hpow hm hconv
  let a := (e.up : ℝ) / e.den
  refine ⟨δ, hδ, fun x => 16 * Kc * h x, hh.const_mul _, fun d hd x hx => ?_⟩
  let Q := lineQ u x
  let S := mass u x - schur Q
  obtain ⟨hpd, hR, hS⟩ := hgeo x hx
  have hx' := mem_orth.mp hx
  have hcb := hbound d hd x hx
  have hmass : ∑ i, P₀.masses k 0 (f i) * x i = mass u x :=
    sum_congr rfl fun i _ =>
      congrArg (fun y : ℝ => y * x i) (line_constant (P := P₀) 0 i (hbL (f i)) (hma i))
  erw [hmass] at hcb
  have hdet : 0 ≤ (loopBlock Q).det ^ (-(d / 2)) := Real.rpow_nonneg hpd.det_pos.le _
  have hprod : 0 ≤ ∏ i, x i ^ (p i - 1) := prod_nonneg fun i _ => pow_nonneg (hx' i).le _
  have hmassn : 0 ≤ mass u x :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx' i).le
  have hM : 0 ≤ 1 + mass u x ^ a := add_nonneg zero_le_one (Real.rpow_nonneg hmassn _)
  have hcirc : 0 ≤ circ f c.den c.cs x := circ_nonneg f _ _ hx'
  have hsqp : (√(loopPair Q v v) * √(loopPair Q w w)) ^ 2 ≤ Kc * circ f c.den c.cs x :=
    hpair x hx' hpd
  have hbase0 : 0 ≤ (∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-(d / 2)) *
      (1 + mass u x ^ a) := mul_nonneg (mul_nonneg hprod hdet) hM
  calc
    _ = (∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-(d / 2)) * (1 + mass u x ^ a) *
        (√(loopPair Q v v) * √(loopPair Q w w)) ^ 2 * ((1 + S) ^ 2 * Real.exp (-S)) := by ring
    _ ≤ (∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-(d / 2)) * (1 + mass u x ^ a) *
        (Kc * circ f c.den c.cs x) * (16 * Real.exp (-(1 / 2 * S))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqp hbase0) (square_decay_le hS)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg hbase0 (mul_nonneg hKc hcirc))
    _ = 16 * Kc * ((∏ i, x i ^ (p i - 1)) * (loopBlock Q).det ^ (-(d / 2)) *
        (1 + mass u x ^ a) * circ f c.den c.cs x * Real.exp (-(1 / 2 * S))) := by ring
    _ ≤ 16 * Kc * h x := mul_le_mul_of_nonneg_left hcb (mul_nonneg (by norm_num) hKc)

/-- **The limit on the mass shell** of a label with a squared numerator that passes the check is
the integral of the density at `d = 4`, for each `t ≥ 0`. -/
theorem isLim_square_integral {L : ℕ} {secs : List Sec} {k K : ℕ} {D : ℤ} {R κ : ℕ} {e : Lab}
    (hF : Fam L secs k K D R κ) (hok : squareOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true)
    (B : Fin (((⟨L, 0, -1, secs⟩ : Prob).sec k).N + ((⟨L, 0, -1, secs⟩ : Prob).sec k).M))
    (hB : e.b = some (B : ℕ)) (t : ℝ) (ht : 0 ≤ t) :
    let P : Prob := ⟨L, 0, -1, secs⟩
    let f := lineEmb (P.sec k) κ
    IsLim P K κ (fun s => ∫ x in orth (Fin (selected (P.sec k) κ).length),
      squareDens P k f (fun i => dgt κ (f i) - 6) B 4 (1 - s) x) t := by
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  have hs : P₀.Shell k 0 D := hF.shell
  have hb0 : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0 := hF.b
  obtain ⟨bn, hbn, hlines, hcv, hcw, hc⟩ := squareOk_data hok
  obtain rfl : bn = (B : ℕ) := Option.some.inj (hbn.symm.trans hB)
  obtain ⟨δ, hδ, h', hh', hmajor⟩ := square_majorant hF hlines hcv hcw hc
  intro _ f
  change squareLines (P.sec k) P.L κ (B : ℕ) = true at hlines
  change (e.cert (P.sec k) P.L κ).ok P.L R = true at hc
  obtain ⟨_, _, _, _, ha_b, hu_b, hv_b⟩ := squareLines_num hlines
  let p := fun i => dgt κ (f i) - 6
  let v := toVec P.L ((P.sec k).var B).u
  let w := toVec P.L ((P.sec k).var B).v
  let u := P.vecs k ∘ f
  let a := (e.up : ℝ) / e.den
  have hil : IsSquareLab P k f p B (idx _ κ) := isSquareLab_of_check hlines B rfl
  have hbase : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q := square_base (P := P₀) hlines hF.rank hc
  have hbL (i : Fin (P.sec k).N) : ((P.sec k).var i).b = 0 := hb0 ((P.sec k).lines i)
  have hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true := fun i => hs.shell.line (f i)
  have hma : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2 :=
    fun i => (squareLines_line hlines (f i)).2
  have hv₀ : v (Fin.last P.L) = 0 := by
    simpa only [v, toVec, Fin.val_last, Int.cast_eq_zero] using hu_b
  have hw₀ : w (Fin.last P.L) = 0 := by
    simpa only [w, toVec, Fin.val_last, Int.cast_eq_zero] using hv_b
  have hgeo : ∀ x ∈ orth (Fin (selected (P.sec k) κ).length),
      (loopBlock (lineQ u x)).PosDef ∧ 0 ≤ schur (lineQ u x) ∧
        0 ≤ mass u x - schur (lineQ u x) :=
    fun x hx => label_geometry (P := P₀) f hs hbase x hx
  -- the integrands near the dimension four
  have hdom : ∀ T : ℝ, ∀ d : ℝ, |d - 4| ≤ min δ 1 → ∀ z : ℝ, 0 ≤ 1 - z → 1 - z ≤ T →
      ∀ x ∈ orth (Fin (selected (P.sec k) κ).length),
        |squareDens P k f p B d z x| ≤ (|T| + 1 + 4) ^ 2 * h' x := by
    intro T d hd z hz hzT x hx
    obtain ⟨hpd, hR, hS⟩ := hgeo x hx
    have hx' := mem_orth.mp hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := square_pairing_bounds hpd hv₀ hw₀ hS
    have hsq : P.sq z = -z := by norm_num [P, Prob.sq]
    have hd5 : |d| ≤ 5 := by
      have := abs_le.mp (hd.trans (min_le_right _ _))
      exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
    have hsM : |P.sq z| ≤ |T| + 1 := by
      rw [hsq, abs_neg]
      have := le_abs_self T
      exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg T]⟩
    have hEm : ((P.sec k).form P.L z).m B = 0 := by
      rw [Sec.form_m, show ((P.sec k).var B).a = 0 from ha_b, hb0 B]
      simp
    have hQ : ((P.sec k).form P.L z).Q (ext P k f x) = lineQ u x := by
      rw [ext, Q_extend, lineQ]
      exact sum_congr rfl fun i _ => congrArg (x i • ·) (Sec.form_line (hl i))
    have hfac : |squareFac P k B d z (ext P k f x)| ≤ (|T| + 1 + 4) ^ 2 *
        ((√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) ^ 2 *
          (1 + (mass u x - schur (lineQ u x))) ^ 2) := by
      simp only [squareFac, insFac, insCross, hQ, hEm]
      exact abs_factor_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS h1 h2 h3 h4 h5 h6 h7 h8
        hd5 hsM
    have hgauss := label_gauss f d z x hsq hl (fun i => hbL (f i)) hma
    obtain ⟨hW, hWV⟩ := QED.FourLoop.Ends.factorial_weight p x hx'
    have hdet : 0 ≤ (loopBlock (lineQ u x)).det ^ (-(d / 2)) := Real.rpow_nonneg hpd.det_pos.le _
    have hexp : Real.exp (-(mass u x - schur (lineQ u x)) - (1 - z) * schur (lineQ u x)) ≤
        Real.exp (-(mass u x - schur (lineQ u x))) :=
      Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hz hR))
    have hmassn : 0 ≤ mass u x :=
      sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx' i).le
    have hM : (1 : ℝ) ≤ 1 + mass u x ^ a := le_add_of_nonneg_right (Real.rpow_nonneg hmassn _)
    have hmaj := hmajor d (hd.trans (min_le_left _ _)) x hx
    dsimp only at hmaj
    set S := mass u x - schur (lineQ u x) with hSdef
    set Y := (√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) ^ 2 with hYdef
    set G := (loopBlock (lineQ u x)).det ^ (-(d / 2)) with hGdef
    have hY : 0 ≤ Y * (1 + S) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod : 0 ≤ ∏ i, x i ^ (p i - 1) := hW.trans hWV
    have hgabs : |((P.sec k).form P.L z).gauss d (P.sq z) (ext P k f x)| ≤ G * Real.exp (-S) := by
      rw [hgauss]
      rw [abs_of_nonneg (mul_nonneg hdet (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left hexp hdet
    calc
      _ = (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) *
          (|squareFac P k B d z (ext P k f x)| *
            |((P.sec k).form P.L z).gauss d (P.sq z) (ext P k f x)|) := by
        rw [squareDens, abs_mul, abs_mul, abs_of_nonneg hW]
      _ ≤ (∏ i, x i ^ (p i - 1)) * (((|T| + 1 + 4) ^ 2 * (Y * (1 + S) ^ 2)) *
          (G * Real.exp (-S))) :=
        mul_le_mul hWV (mul_le_mul hfac hgabs (abs_nonneg _) (mul_nonneg (sq_nonneg _) hY))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod
      _ = (|T| + 1 + 4) ^ 2 * ((∏ i, x i ^ (p i - 1)) * G * 1 * (Y * (1 + S) ^ 2) *
          Real.exp (-S)) := by ring
      _ ≤ (|T| + 1 + 4) ^ 2 * h' x := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hmaj) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (mul_nonneg hprod hdet)) hY) (Real.exp_pos _).le
  have hz : 1 - t ∈ Set.Iic (1 : ℝ) := sub_le_self _ ht
  have hg : IntegrableOn (fun x => (|2 - (1 - t)| + 1 + 4) ^ 2 * h' x)
      (orth (Fin (selected (P.sec k) κ).length)) := hh'.const_mul _
  have hlim := (tendsto_val_square P k _ f p B (idx _ κ) (Set.Iic 1) (1 - t) _ toFour hil hz
    (fun d z hi _ hz' => hF.fine d z hi hz') hbase hg
    (eventually_bounded (lt_min hδ zero_lt_one) fun d hd z hz₀ hzT x hx =>
      hdom (2 - (1 - t)) d hd z hz₀ hzT x hx)
    inferInstance nhdsWithin_le_nhds toFour_irr).2
  change Tendsto (fun q : ℝ × ℝ => P.packVal K q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] (1 - t))
    (𝓝 (((∫ x in orth (Fin (selected (P.sec k) κ).length),
      squareDens P k f p B 4 (1 - t) x : ℝ)) : ℂ))
  simpa only [Prob.packVal_eq (show (P.sec k).K = K from hF.hK) hF.hk] using hlim

/-- **The mass shell for a label with a squared numerator.** Under the family conditions and a
passing check with `0 < up ≤ den`, the joint limit for `d → 4` and `z → 1 - t` exists for every
`t ≥ 0` and is analytic for `t > 0`. On `0 < t < 1`, the change from the shell value and each
positive Euler derivative have a bound of order `t ^ (up / den)`. -/
theorem exists_shell_rate_square :
    ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ : ℕ) (e : Lab), Fam L secs k K D R κ →
      squareOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true → 0 < e.up → e.up ≤ e.den →
      ∃ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) ∧
        AnalyticOnNhd ℝ F (Set.Ioi 0) ∧
        (∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t - F 0| ≤ C * t ^ ((e.up : ℝ) / e.den)) ∧
        ∀ n : ℕ, n ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          |theta^[n] F t| ≤ C * t ^ ((e.up : ℝ) / e.den) := by
  intro L secs k K D R κ e hF hok hup hu
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let P : Prob := ⟨L, 0, -1, secs⟩
  have hs : P₀.Shell k 0 D := hF.shell
  have hb0 : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0 := hF.b
  obtain ⟨bn, hbn, hlines, hcv, hcw, hc⟩ := squareOk_data hok
  obtain ⟨δ, hδ, h', hh', hmajor⟩ := square_majorant hF hlines hcv hcw hc
  change squareLines (P.sec k) P.L κ bn = true at hlines
  change (e.cert (P.sec k) P.L κ).ok P.L R = true at hc
  obtain ⟨_, hK', _, _, ha_b, hu_b, hv_b⟩ := squareLines_num hlines
  let B : Fin ((P.sec k).N + (P.sec k).M) := ⟨bn, hK'⟩
  have hlim := isLim_square_integral hF hok B hbn
  let f := lineEmb (P.sec k) κ
  let p := fun i => dgt κ (f i) - 6
  let v := toVec P.L ((P.sec k).var B).u
  let w := toVec P.L ((P.sec k).var B).v
  let u := P.vecs k ∘ f
  have hbase : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q := square_base (P := P₀) hlines hF.rank hc
  have hbL (i : Fin (P.sec k).N) : ((P.sec k).var i).b = 0 := hb0 ((P.sec k).lines i)
  have hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true := fun i => hs.shell.line (f i)
  have hma : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2 :=
    fun i => (squareLines_line hlines (f i)).2
  have hv₀ : v (Fin.last P.L) = 0 := by
    simpa only [v, toVec, Fin.val_last, Int.cast_eq_zero] using hu_b
  have hw₀ : w (Fin.last P.L) = 0 := by
    simpa only [w, toVec, Fin.val_last, Int.cast_eq_zero] using hv_b
  have hgeo : ∀ x ∈ orth (Fin (selected (P.sec k) κ).length),
      (loopBlock (lineQ u x)).PosDef ∧ 0 ≤ schur (lineQ u x) ∧
        0 ≤ mass u x - schur (lineQ u x) :=
    fun x hx => label_geometry (P := P₀) f hs hbase x hx
  have hden : 0 < e.den := by
    have h := hc
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.1
  set a := (e.up : ℝ) / e.den with hadef
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hup) (Nat.cast_pos.mpr hden)
  have ha₁ : a ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr hden)).mpr (by simpa using hu)
  -- the coefficients of the powers of `t` in the dimension four
  let μ := (volume : Measure (Fin (selected (P.sec k) κ).length → ℝ)).restrict (orth _)
  let Rf := fun x => schur (lineQ u x)
  let Sf := fun x => mass u x - Rf x
  let sq := fun (s : ℝ) x => squareNum (lineQ u x) v w s
  let A := fun x => wgt u p x * sq (-1) x
  let A₁ := fun x => wgt u p x * ((4 * sq 0 x - sq 1 x - 3 * sq (-1) x) / 2)
  let A₂ := fun x => wgt u p x * ((sq 1 x + sq (-1) x - 2 * sq 0 x) / 2)
  have hor : ∀ᵐ x ∂μ, x ∈ orth (Fin (selected (P.sec k) κ).length) :=
    ae_restrict_mem measurableSet_orth
  have hR : Measurable Rf := measurable_schur u
  have hS : Measurable Sf := (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_pi_apply i)).sub hR
  have hQc := continuous_lineQ u
  have hsqm : ∀ s, Measurable (sq s) := by
    intro s
    have hp : ∀ y z : Fin (P.L + 1) → ℝ, Measurable fun x => loopPair (lineQ u x) y z :=
      fun y z => QED.FourLoop.Ends.measurable_loopPairing hQc (fun _ => measurable_const)
        (fun _ => measurable_const)
    have hcen : ∀ y : Fin (P.L + 1) → ℝ, Measurable fun x => centerVal (lineQ u x) y :=
      fun y => measurable_const.sub (QED.FourLoop.Ends.measurable_loopPairing hQc
        (fun _ => measurable_const) (fun _ => (hQc.matrix_elem _ _).measurable))
    exact ((((hp v w).const_mul 2).add (((hcen v).mul (hcen w)).const_mul s)).pow_const 2
      |>.add (((hp v v).mul (hp w w)).add ((hp v w).pow_const 2))).add
      (((((hp v v).mul ((hcen w).pow_const 2)).add ((hp w w).mul ((hcen v).pow_const 2))).add
        (((hp v w).add (hp w v)).mul ((hcen v).mul (hcen w)))).const_mul (s / 2))
  have hW : Measurable (wgt u p) := measurable_wgt u p
  have hA : Measurable A := hW.mul (hsqm _)
  have hA₁ : Measurable A₁ :=
    hW.mul (((((hsqm 0).const_mul 4).sub (hsqm 1)).sub ((hsqm (-1)).const_mul 3)).div_const 2)
  have hA₂ : Measurable A₂ :=
    hW.mul ((((hsqm 1).add (hsqm (-1))).sub ((hsqm 0).const_mul 2)).div_const 2)
  have hR₀ : ∀ᵐ x ∂μ, 0 ≤ Rf x := hor.mono fun x hx => (hgeo x hx).2.1
  have hmom : ∀ᵐ x ∂μ,
      (|A x| + |A₁ x| + |A₂ x|) * (1 + Rf x ^ a) * Real.exp (-(Sf x)) ≤ 42 * h' x := by
    filter_upwards [hor] with x hx
    obtain ⟨hpd, hRx, hSx⟩ := hgeo x hx
    have hx' := mem_orth.mp hx
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := square_pairing_bounds hpd hv₀ hw₀ hSx
    set S := mass u x - schur (lineQ u x) with hSdef
    set Y := (√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) ^ 2 with hYdef
    have hY : 0 ≤ Y * (1 + S) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : ∀ s : ℝ, |s| ≤ 1 → |sq s x| ≤ 6 * (Y * (1 + S) ^ 2) := by
      intro s hs1
      refine (abs_squareNum_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hSx h1 h2 h3 h4 h5 h6 h7
        h8 s).trans ?_
      have hsS : |s| * S ≤ S := (mul_le_mul_of_nonneg_right hs1 hSx).trans_eq (one_mul _)
      have hsS₀ : 0 ≤ |s| * S := mul_nonneg (abs_nonneg _) hSx
      have hpoly : 6 + 6 * (|s| * S) + (|s| * S) ^ 2 ≤ 6 * (1 + S) ^ 2 := by
        nlinarith only [hsS, hsS₀, hSx, mul_self_le_mul_self hsS₀ hsS]
      exact (mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)).trans_eq (by rw [hYdef]; ring)
    have hm1 := hsq (-1) (by simp)
    have h0 := hsq 0 (by simp)
    have hp1 := hsq 1 (by simp)
    obtain ⟨hWn, hWV⟩ := QED.FourLoop.Ends.factorial_weight p x hx'
    have hdet : 0 ≤ (loopBlock (lineQ u x)).det ^ (-(2 : ℝ)) := Real.rpow_nonneg hpd.det_pos.le _
    have hwg : 0 ≤ wgt u p x := mul_nonneg hWn hdet
    have hwle : wgt u p x ≤ (∏ i, x i ^ (p i - 1)) * (loopBlock (lineQ u x)).det ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hWV hdet
    have e1 : |(4 * sq 0 x - sq 1 x - 3 * sq (-1) x) / 2| ≤ 24 * (Y * (1 + S) ^ 2) := by
      have a0 := abs_le.mp h0
      have a1 := abs_le.mp hp1
      have a2 := abs_le.mp hm1
      exact abs_le.mpr ⟨by linarith [a0.1, a1.2, a2.2], by linarith [a0.2, a1.1, a2.1]⟩
    have e2 : |(sq 1 x + sq (-1) x - 2 * sq 0 x) / 2| ≤ 12 * (Y * (1 + S) ^ 2) := by
      have a0 := abs_le.mp h0
      have a1 := abs_le.mp hp1
      have a2 := abs_le.mp hm1
      exact abs_le.mpr ⟨by linarith [a0.2, a1.1, a2.1], by linarith [a0.1, a1.2, a2.2]⟩
    have hsum : |A x| + |A₁ x| + |A₂ x| ≤ wgt u p x * (42 * (Y * (1 + S) ^ 2)) := by
      simp only [A, A₁, A₂]
      rw [abs_mul, abs_mul (wgt u p x), abs_mul (wgt u p x), abs_of_nonneg hwg]
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm1 e1) e2) hwg
      linarith only [this]
    have hRS : Rf x ≤ mass u x := by
      have : 0 ≤ mass u x - Rf x := hSx
      linarith
    have hpow1 : 1 + Rf x ^ a ≤ 1 + mass u x ^ a :=
      add_le_add le_rfl (Real.rpow_le_rpow hRx hRS ha.le)
    have hRpow : 0 ≤ 1 + Rf x ^ a := add_nonneg zero_le_one (Real.rpow_nonneg hRx _)
    have hmaj := hmajor 4 (by simpa using hδ.le) x hx
    dsimp only at hmaj
    rw [show -((4 : ℝ) / 2) = -2 by norm_num] at hmaj
    have hmassn : 0 ≤ 1 + mass u x ^ a := hRpow.trans hpow1
    calc
      _ ≤ ((∏ i, x i ^ (p i - 1)) * (loopBlock (lineQ u x)).det ^ (-(2 : ℝ)) *
          (42 * (Y * (1 + S) ^ 2))) * (1 + mass u x ^ a) * Real.exp (-S) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hpow1 hRpow ?_) (Real.exp_pos _).le
        · exact hsum.trans (mul_le_mul_of_nonneg_right hwle (mul_nonneg (by norm_num) hY))
        · exact mul_nonneg (hwg.trans hwle) (mul_nonneg (by norm_num) hY)
      _ = 42 * ((∏ i, x i ^ (p i - 1)) * (loopBlock (lineQ u x)).det ^ (-(2 : ℝ)) *
          (1 + mass u x ^ a) * (Y * (1 + S) ^ 2) * Real.exp (-S)) := by ring
      _ ≤ 42 * h' x := mul_le_mul_of_nonneg_left hmaj (by norm_num)
  -- the three integrals
  have hH : Integrable (fun x => 42 * h' x) μ := Integrable.const_mul hh' 42
  have hmom₁ : ∀ᵐ x ∂μ,
      (|A x| + |A₁ x|) * (1 + Rf x ^ a) * Real.exp (-(Sf x)) ≤ 42 * h' x := by
    filter_upwards [hmom, hR₀] with x hx hr
    refine le_trans ?_ hx
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _))
      (add_nonneg zero_le_one (Real.rpow_nonneg hr _))) (Real.exp_pos _).le
  have hmom₂ : ∀ᵐ x ∂μ,
      (|(0 : ℝ)| + |A₂ x|) * (1 + Rf x ^ a) * Real.exp (-(Sf x)) ≤ 42 * h' x := by
    filter_upwards [hmom, hR₀] with x hx hr
    refine le_trans ?_ hx
    rw [abs_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) le_rfl)
      (add_nonneg zero_le_one (Real.rpow_nonneg hr _))) (Real.exp_pos _).le
  let L₁ := lap μ A A₁ Sf Rf
  let L₂ := lap μ (fun _ => 0) A₂ Sf Rf
  have hL₁a : AnalyticOnNhd ℝ L₁ (Ioi 0) := analytic_lap_of_moment hA hA₁ hS hR hR₀ hH hmom₁
  have hL₂a : AnalyticOnNhd ℝ L₂ (Ioi 0) :=
    analytic_lap_of_moment measurable_const hA₂ hS hR hR₀ hH hmom₂
  have hL₁r := lap_rate _ _ μ A A₁ Sf Rf _ a hA hA₁ hS hR ha ha₁ hR₀ hH hmom₁
  have hL₂r := lap_rate _ _ μ (fun _ => 0) A₂ Sf Rf _ a measurable_const hA₂ hS hR ha ha₁ hR₀ hH
    hmom₂
  have hidm : AnalyticOnNhd ℝ (fun t => t * L₂ t) (Ioi 0) := analyticOnNhd_id.mul hL₂a
  let F := fun t => L₁ t + t * L₂ t
  -- the integral at the dimension four
  have hint : ∀ t : ℝ, 0 ≤ t →
      ∫ x in orth (Fin (selected (P.sec k) κ).length), squareDens P k f p B 4 (1 - t) x = F t := by
    intro t ht
    have hker : ∀ C : (Fin (selected (P.sec k) κ).length → ℝ) → ℝ, Measurable C →
        (∀ x ∈ orth (Fin (selected (P.sec k) κ).length), |C x| ≤ |A x| + |A₁ x| + |A₂ x|) →
        Integrable (fun x => C x * Real.exp (-(Sf x) - t * Rf x)) μ := by
      intro C hC hle
      refine Integrable.mono' hH
        (hC.mul (hS.neg.sub (hR.const_mul t)).exp).aestronglyMeasurable ?_
      filter_upwards [hor, hmom, hR₀] with x hx hmx hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine le_trans ?_ hmx
      have hsum₀ : 0 ≤ |A x| + |A₁ x| + |A₂ x| := by positivity
      refine mul_le_mul ((hle x hx).trans (le_mul_of_one_le_right hsum₀
        (le_add_of_nonneg_right (Real.rpow_nonneg hr _))))
        (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg ht hr))) (Real.exp_pos _).le
        (mul_nonneg hsum₀ (add_nonneg zero_le_one (Real.rpow_nonneg hr _)))
    have i₀ := hker A hA fun x _ => by
      linarith [abs_nonneg (A₁ x), abs_nonneg (A₂ x)]
    have i₁ := hker A₁ hA₁ fun x _ => by
      linarith [abs_nonneg (A x), abs_nonneg (A₂ x)]
    have i₂ := hker A₂ hA₂ fun x _ => by
      linarith [abs_nonneg (A x), abs_nonneg (A₁ x)]
    have I₁ : Integrable (fun x => (A x + t * A₁ x) * Real.exp (-(Sf x) - t * Rf x)) μ := by
      refine (i₀.add (i₁.const_mul t)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply]
      ring
    have I₂ : Integrable (fun x => (0 + t * A₂ x) * Real.exp (-(Sf x) - t * Rf x)) μ := by
      refine (i₂.const_mul t).congr (ae_of_all _ fun x => ?_)
      ring
    simp only [F, L₁, L₂, lap]
    rw [← integral_const_mul, ← integral_add I₁ (I₂.const_mul t)]
    refine integral_congr_ae ?_
    filter_upwards [hor] with x hx
    rw [squareDens_eq P k f p B t x rfl rfl hl (fun i => ⟨hbL (f i), hma i⟩)
      (show ((P.sec k).var B).a = 0 from ha_b) (hb0 B),
      show squareNum (lineQ (P.vecs k ∘ f) x) (toVec P.L ((P.sec k).var B).u)
        (toVec P.L ((P.sec k).var B).v) (t - 1) = _ from squareNum_eq _ _ _ t]
    simp only [A, A₁, A₂, sq, Sf, Rf, u, v, w]
    ring
  refine ⟨F, fun t ht => ?_, hL₁a.add hidm, ?_, fun n hn => ?_⟩
  · -- the limit
    have h := hlim t ht
    change Tendsto _ _ (𝓝 (((∫ x in orth (Fin (selected (P.sec k) κ).length),
      squareDens P k f p B 4 (1 - t) x : ℝ)) : ℂ)) at h
    rw [hint t ht] at h
    exact h
  · -- the rate
    obtain ⟨C₁, hC₁⟩ := hL₁r.1
    obtain ⟨C₂, hC₂⟩ := hL₂r.1
    refine ⟨C₁ + (|L₂ 0| + |C₂|), fun t ht => ?_⟩
    have ht₀ := ht.1
    have htpow : t ≤ t ^ a := Real.self_le_rpow_of_le_one ht₀.le ht.2.le ha₁
    have htpow1 : t ^ a ≤ 1 := Real.rpow_le_one ht₀.le ht.2.le ha.le
    have hL₂t : |L₂ t| ≤ |L₂ 0| + |C₂| := by
      have h1 : |L₂ t - L₂ 0| ≤ |C₂| := (hC₂ t ht).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht₀.le _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) htpow1))
      have h2 := abs_add_le (L₂ t - L₂ 0) (L₂ 0)
      rw [sub_add_cancel] at h2
      linarith
    have hF₀ : F 0 = L₁ 0 := by simp [F]
    have hF₁ : F t - F 0 = (L₁ t - L₁ 0) + t * L₂ t := by
      rw [hF₀]
      simp only [F]
      ring
    rw [hF₁, add_mul C₁]
    refine (abs_add_le _ _).trans (add_le_add (hC₁ t ht) ?_)
    rw [abs_mul, abs_of_pos ht₀, mul_comm (|L₂ 0| + |C₂|)]
    exact mul_le_mul htpow hL₂t (abs_nonneg _) (Real.rpow_nonneg ht₀.le _)
  · -- the derivatives
    have hb : ∀ m : ℕ, ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |theta^[m] L₂ t| ≤ C * t ^ (0 : ℝ) := by
      intro m
      have key : ∀ (g : ℝ → ℝ), (∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t| ≤ C * t ^ a) →
          ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t| ≤ C := by
        rintro g ⟨C, hC⟩
        exact ⟨|C|, fun t ht => (hC t ht).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg ht.1.le _)).trans (mul_le_of_le_one_right (abs_nonneg _)
          (Real.rpow_le_one ht.1.le ht.2.le ha.le)))⟩
      simp only [Real.rpow_zero, mul_one]
      rcases eq_or_ne m 0 with rfl | hm0
      · obtain ⟨C, hC⟩ := key _ hL₂r.1
        refine ⟨C + |L₂ 0|, fun t ht => ?_⟩
        have h2 := abs_add_le (L₂ t - L₂ 0) (L₂ 0)
        rw [sub_add_cancel] at h2
        exact h2.trans (add_le_add (hC t ht) le_rfl)
      · exact key _ (hL₂r.2 m hm0)
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
    have hL₂b : EulerBound (Set.Ioo 0 1) 0 L₂ := ⟨hL₂a.mono hsub, hb⟩
    obtain ⟨C₁, hC₁⟩ := hL₁r.2 n hn
    obtain ⟨C₂, hC₂⟩ := (hL₂b.mul_id isOpen_Ioo fun _ h => h.1).2 n
    refine ⟨C₁ + |C₂|, fun t ht => ?_⟩
    have ht₀ := ht.1
    have htpow : t ≤ t ^ a := Real.self_le_rpow_of_le_one ht₀.le ht.2.le ha₁
    have h₂ := hC₂ t ht
    rw [zero_add, Real.rpow_one] at h₂
    rw [theta_add_on isOpen_Ioo (hL₁a.mono hsub) (hidm.mono hsub) n ht, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hC₁ t ht) (h₂.trans ?_))
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) ht₀.le).trans
      (mul_le_mul_of_nonneg_left htpow (abs_nonneg _))

end

end QED.FourLoop.Ends

end
