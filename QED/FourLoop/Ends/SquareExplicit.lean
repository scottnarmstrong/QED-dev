/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.SquareShell
import all QED.FourLoop.Ends.Circuits
import all QED.FourLoop.Ends.CommonBound
import all QED.FourLoop.Ends.HalfPower
import all QED.FourLoop.Ends.NumShell

/-!
# Explicit bounds for squared and for simple numerators

* `abs_le_square`, `abs_le_one_of_pairings`: **the bounds of the certificates that pass
  `squareBoundOk` and `oneBoundOk`**.

The factor of the numerator is bounded by the pairings of the two forms with themselves and the
mass minus the Schur complement. Half of the decay absorbs the polynomial in the latter, and
doubling the parameters gives the constants of the checks.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk
open scoped ENNReal

namespace QED.FourLoop.Ends

noncomputable section

/-- The fast label with the same lines, powers and bound and without regions, in the type for one
numerator. -/
private abbrev asNumOne {A : Type} (c : FastLab A) : FastLab NumOne :=
  ⟨c.key, c.on, c.bs, c.pw, c.B, c.tb, []⟩

/-- The square roots of the two self-pairings multiply to the product of the two norms. -/
private def pairNorm {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (v w : Fin (L + 1) → ℝ) : ℝ :=
  √(loopPair Q v v) * √(loopPair Q w w)

/-- The product of the two pairing norms is nonnegative. -/
private theorem pairNorm_nonneg {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (v w : Fin (L + 1) → ℝ) : 0 ≤ pairNorm Q v w :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Squaring the product of the pairing norms gives the product of the self-pairings. -/
private theorem pairNorm_sq {L : ℕ} {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (h : (loopBlock Q).PosDef) (v w : Fin (L + 1) → ℝ) :
    pairNorm Q v w ^ 2 = loopPair Q v v * loopPair Q w w := by
  rw [pairNorm, mul_pow, Real.sq_sqrt (loopPair_self_nonneg h v),
    Real.sq_sqrt (loopPair_self_nonneg h w)]

/-- Dilating the form scales each pairing by the reciprocal dilation. -/
private theorem pair_dilate {L : ℕ} {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (h : IsUnit (loopBlock Q).det) (v w : Fin (L + 1) → ℝ) :
    loopPair ((2 : ℝ) • Q) v w = (2 : ℝ)⁻¹ * loopPair Q v w := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [loopPair, loopPair, show loopBlock ((2 : ℝ) • Q) = (2 : ℝ) • loopBlock Q from rfl,
    Matrix.inv_smul _ _ h, smul_mulVec, dotProduct_smul, smul_eq_mul, invOf_eq_inv]

/-- Doubling the parameters divides the product of the two pairing norms by two. -/
private theorem pairNorm_double {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ}
    {x : Fin m → ℝ} (h : 0 < lineDet u x) (v w : Fin (L + 1) → ℝ) :
    pairNorm (lineQ u ((2 : ℝ) • x)) v w = pairNorm (lineQ u x) v w / 2 := by
  have hU : IsUnit (loopBlock (lineQ u x)).det := isUnit_iff_ne_zero.mpr h.ne'
  rw [lineQ_smul, pairNorm, pairNorm, pair_dilate hU, pair_dilate hU,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc
    _ = (√((2 : ℝ)⁻¹)) ^ 2 *
        (√(loopPair (lineQ u x) v v) * √(loopPair (lineQ u x) w w)) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]; ring

/-- Half the exponential absorbs the quadratic numerator polynomial with constant nine. -/
private theorem square_half_decay {S : ℝ} (hS : 0 ≤ S) :
    (6 + 6 * S + S ^ 2) * Real.exp (-S) ≤ 9 * Real.exp (-(S / 2)) := by
  let a := S / 2
  have ha : 0 ≤ a := by positivity
  have he := Real.sum_le_exp_of_nonneg ha 4
  norm_num [Finset.sum_range_succ] at he
  have h : 6 + 6 * S + S ^ 2 ≤ 9 * Real.exp a := by
    have hpoly : 6 + 12 * a + 4 * a ^ 2 ≤ 9 * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
      by_cases h₁ : a ≤ 1
      · nlinarith only [h₁, sq_nonneg a, pow_nonneg ha 3]
      · nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (le_of_not_ge h₁)),
          sq_nonneg (a - 1)]
    calc
      _ = 6 + 12 * a + 4 * a ^ 2 := by dsimp [a]; ring
      _ ≤ _ := hpoly.trans (by linarith only [he])
  refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  dsimp [a]
  ring

/-- The squared factor is bounded by the squared pairing norms and the quadratic gap polynomial. -/
private theorem squared_factor_le {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ}
    {x : Fin m → ℝ} {v w : Fin (L + 1) → ℝ} (hp : (loopBlock (lineQ u x)).PosDef)
    (hv : v (Fin.last L) = 0) (hw : w (Fin.last L) = 0) (hS : 0 ≤ gap u x) (s : ℝ) :
    let Q := lineQ u x
    |squareNum Q v w s| ≤
      max 1 |s| ^ 2 * pairNorm Q v w ^ 2 * (6 + 6 * gap u x + gap u x ^ 2) := by
  let Q := lineQ u x
  let V := √(loopPair Q v v)
  let W := √(loopPair Q w w)
  let S := gap u x
  let μ := max 1 |s|
  have hμ : 1 ≤ μ := le_max_left _ _
  have hμ₀ : 0 ≤ μ := zero_le_one.trans hμ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := square_pairing_bounds hp hv hw hS
  have hpair := abs_squareNum_le (Real.sqrt_nonneg (loopPair Q v v))
    (Real.sqrt_nonneg (loopPair Q w w)) hS h1 h2 h3 h4 h5 h6 h7 h8 s
  have hlin : |s| * S ≤ μ * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS
  have hμ₂ : μ ≤ μ ^ 2 := by simpa [pow_two] using le_mul_of_one_le_left hμ₀ hμ
  have hpoly : 6 + 6 * (|s| * S) + (|s| * S) ^ 2 ≤ μ ^ 2 * (6 + 6 * S + S ^ 2) := by
    calc
      _ ≤ 6 + 6 * (μ * S) + (μ * S) ^ 2 :=
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 6)) _)
          (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hS) hlin 2)
      _ ≤ 6 * μ ^ 2 + 6 * (μ ^ 2 * S) + (μ * S) ^ 2 :=
        add_le_add (add_le_add (by nlinarith only [hμ, hμ₂])
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ₂ hS) (by norm_num))) le_rfl
      _ = _ := by ring
  exact hpair.trans ((mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)).trans_eq (by
    change (V * W) ^ 2 * (μ ^ 2 * (6 + 6 * S + S ^ 2)) = _
    unfold pairNorm
    ring))

/-- At fixed dimension the shell exponential absorbs a numerator polynomial bound. -/
private theorem density_half_decay {W a R t M N P S : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (ha : |a| ≤ M * P)
    (hP : P * Real.exp (-S) ≤ N * Real.exp (-(S / 2))) :
    |W * a * Real.exp (-S - t * R)| ≤ M * N * (W * Real.exp (-(S / 2))) := by
  have hE : Real.exp (-(t * R)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht hR))
  rw [sub_eq_add_neg, Real.exp_add, abs_mul, abs_mul W, abs_of_nonneg hW,
    abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)), ← mul_assoc]
  calc
    _ ≤ W * |a| * Real.exp (-S) := mul_le_of_le_one_right (by positivity) hE
    _ ≤ W * (M * P) * Real.exp (-S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hW) (Real.exp_nonneg _)
    _ = M * W * (P * Real.exp (-S)) := by ring
    _ ≤ M * W * (N * Real.exp (-(S / 2))) := mul_le_mul_of_nonneg_left hP (mul_nonneg hM hW)
    _ = _ := by ring

/-- The volume factor from doubling restores the full sum of the line powers. -/
private theorem pow_sum_with_volume {A : Type} (c : FastLab A)
    (hp : ∀ i : Fin c.on.length, 1 ≤ fastPower (asNumOne c) i) :
    powSum c = (∑ i : Fin c.on.length, (fastPower (asNumOne c) i - 1)) + c.on.length := by
  have h (i : Fin c.on.length) : fastPower (asNumOne c) i = dgt c.key c.on[i.val] - 6 := by
    simp only [fastPower, List.getD_eq_getElem _ _ i.isLt]
  rw [powSum, ← Fin.sum_univ_fun_getElem]
  calc
    _ = ∑ i : Fin c.on.length, ((fastPower (asNumOne c) i - 1) + 1) :=
      sum_congr rfl fun i _ => (h i).symm.trans (Nat.sub_add_cancel (hp i)).symm
    _ = _ := by simp [sum_add_distrib]

/-- The midpoint of the certified dimension interval bounds the shell integral. -/
private theorem certified_shell_integral {A : Type} {P : Prob} {k q Dd a : ℕ}
    {c : FastLab A} {T : A → List NumTerm} {G : (Fin c.on.length → ℝ) → ℝ}
    (hgeo : c.geo P k = true) (hDd : 0 < Dd) (hsum : c.sum q Dd 1 T = some a)
    (hG : ∀ r ∈ c.rs, ∀ x, (∀ i, 0 < x i) → |G x| ≤ lval (extY c.on.length x)
      (loopBlock (GaussCert.lineQ P.L c.on.length (c.num.V P k) x)).det (T r.o)) :
    (∫⁻ x in orth (Fin c.on.length),
      ENNReal.ofReal (|G x| * fastDensity P k (asNumOne c) 2 x)) ≤ ENNReal.ofReal (ofUnit a) := by
  have hD : (((2 * Dd : ℕ) : ℝ) / Dd) = 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hDd.ne')]
  simpa only [fastDensity, fastPower, asNumOne, FastLab.num, NumLab.V, NumLab.bk,
    hD, Real.one_rpow, mul_one] using
    c.lintegral_le hgeo one_pos hDd hsum (D := 2 * Dd) (by omega) (by omega) hG (t := 1) le_rfl

/-- Change of variables transfers a half-decay bound to the certified shell integral. -/
private theorem integral_of_half_decay {A : Type} {P : Prob} {k : ℕ}
    {c : FastLab A} {f : Fin c.on.length ↪ Fin (P.sec k).N} {g : (Fin c.on.length → ℝ) → ℝ}
    {b : Var} {n : ℕ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hf : ∀ i, (f i : ℕ) = c.on[i.val])
    (hp : ∀ i : Fin c.on.length, 1 ≤ fastPower (asNumOne c) i)
    (hb : ∀ i, ((P.sec k).var (f i)).b = 0) (hgeo : c.geo P k = true)
    (hpoint : ∀ x ∈ orth (Fin c.on.length), |g x| ≤
      C * (pairNorm (lineQ (P.vecs k ∘ f) x) (toVec P.L b.u) (toVec P.L b.v) ^ n *
        wgt (P.vecs k ∘ f) (fun i => fastPower (asNumOne c) i) x *
        Real.exp (-(gap (P.vecs k ∘ f) x / 2))))
    (hint : (∫⁻ x in orth (Fin c.on.length), ENNReal.ofReal
      (|pairNorm (lineSum P.L c.on.length (c.num.V P k) x)
        (toVec P.L b.u) (toVec P.L b.v) ^ n| *
        fastDensity P k (asNumOne c) 2 x)) ≤ ENNReal.ofReal B) :
    |∫ x in orth (Fin c.on.length), g x| ≤
      C * (B * 2 ^ powSum c / ((facProd c.lab : ℝ) * 2 ^ (2 * P.L + n))) := by
  let c' := asNumOne c
  let u := P.vecs k ∘ f
  let p (i : Fin c.on.length) := fastPower c' i
  let C' : ℝ := C * 2 ^ (∑ i, (p i - 1)) / ((facProd c.lab : ℝ) * 2 ^ (2 * P.L + n))
  have hfac : 0 < (facProd c.lab : ℝ) := fastFactorials_pos c'
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have h₂ : 0 < (2 : ℝ) := by norm_num
  let G (x : Fin c.on.length → ℝ) :=
    |pairNorm (lineSum P.L c.on.length (c.num.V P k) x) (toVec P.L b.u) (toVec P.L b.v) ^ n| *
      fastDensity P k c' 2 x
  have hbound (x : Fin c.on.length → ℝ) (hx : x ∈ orth (Fin c.on.length)) :
      |g ((2 : ℝ) • x)| ≤ C' * G x := by
    have hQ : lineQ u x = lineSum P.L c.on.length (c.num.V P k) x :=
      lineQ_eq_fast (c := c') hf x
    have hdet : 0 < lineDet u x := by
      rw [lineDet, hQ]
      exact det_pos_of_base (exists_base_of_geoF hgeo) (mem_orth.mp hx)
    have hW := shell_weight_eq (c := c') hf hp hb x
    have hh := hpoint ((2 : ℝ) • x) ((smul_mem_orth h₂ x).mpr hx)
    change |g ((2 : ℝ) • x)| ≤
      C * (pairNorm (lineQ u ((2 : ℝ) • x)) (toVec P.L b.u) (toVec P.L b.v) ^ n *
        wgt u p ((2 : ℝ) • x) * Real.exp (-(gap u ((2 : ℝ) • x) / 2))) at hh
    change wgt u p x * Real.exp (-gap u x) = _ at hW
    rw [pairNorm_double hdet, wgt_two u p hdet, gap_smul u h₂ hdet, mul_div_cancel_left₀ _ h₂.ne',
      hQ] at hh
    dsimp only [C', G]
    rw [abs_of_nonneg (pow_nonneg (pairNorm_nonneg _ _ _) _)]
    refine hh.trans_eq ?_
    calc
      _ = C * ((pairNorm (lineSum P.L c.on.length (c.num.V P k) x)
          (toVec P.L b.u) (toVec P.L b.v) / 2) ^ n *
          ((2 : ℝ) ^ (∑ i, (p i - 1)) / 2 ^ (2 * P.L) *
            (wgt u p x * Real.exp (-gap u x)))) := by ring
      _ = _ := by
        rw [hW, show facProd c'.lab = facProd c.lab from rfl]
        simp only [pow_add, div_eq_mul_inv, _root_.mul_inv_rev]
        ring_nf
        simp only [one_div]
        ac_rfl
  have hmain := abs_integral_le_bound hC' hB hbound (show _ ≤ _ from hint)
  rw [integral_double g, abs_mul, abs_of_nonneg (pow_nonneg h₂.le _)]
  refine (mul_le_mul_of_nonneg_left hmain (pow_nonneg h₂.le _)).trans_eq ?_
  rw [pow_sum_with_volume c hp, pow_add]
  dsimp only [C']
  ring

/-- The comparison of natural numbers in a check gives the bound in real numbers. -/
private theorem certificate_arithmetic {A : Type} {c : FastLab A} {L n N a : ℕ}
    (h : N * a * 2 ^ powSum c ≤ c.B * unit * facProd c.lab * 2 ^ (2 * L + n)) :
    (N : ℝ) * (ofUnit a * 2 ^ powSum c / ((facProd c.lab : ℝ) * 2 ^ (2 * L + n))) ≤ c.B := by
  have hf : 0 < (facProd c.lab : ℝ) := fastFactorials_pos (asNumOne c)
  have hu := unit_pos
  have hr : (N : ℝ) * a * 2 ^ powSum c ≤ c.B * (unit : ℝ) * facProd c.lab * 2 ^ (2 * L + n) := by
    exact_mod_cast h
  calc
    _ = ((N : ℝ) * a * 2 ^ powSum c) / ((unit : ℝ) * facProd c.lab * 2 ^ (2 * L + n)) := by
      simp only [ofUnit, div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hr.trans_eq (by ring))


/-- Each checked self-pairing contributes one factor to the bound on the squared norms. -/
private theorem square_pairing_region {L m : ℕ} {V : List (List ℤ)} {v w : List ℤ}
    {o : NumSquare} {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hdet : 0 < (loopBlock (GaussCert.lineQ L m V x)).det) (h : o.ok L m V v w = true) :
    |pairNorm (lineSum L m V x) (toVec L v) (toVec L w) ^ 2| ≤
      lval (extY m x) (loopBlock (GaussCert.lineQ L m V x)).det (o.terms L m V v w) := by
  rw [NumSquare.ok, Bool.and_eq_true] at h
  change |pairNorm (GaussCert.lineQ L m V x) (toVec L v) (toVec L w) ^ 2| ≤ _
  rw [pairNorm_sq (posDef_lineQ hx hdet), abs_mul, NumSquare.terms, lval_mul]
  exact mul_le_mul (PAlt.abs_le hx (extY_val x) (extY_pos hx) hdet h.1)
    (PAlt.abs_le hx (extY_val x) (extY_pos hx) hdet h.2) (abs_nonneg _) (lval_nonneg hdet.le _)

/-- The squared density at dimension four is bounded by the squared norms and half the decay. -/
private theorem square_density_bound {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {b : Fin ((P.sec k).N + (P.sec k).M)}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2)
    (ha : ((P.sec k).var b).a = 0) (hb : ((P.sec k).var b).b = 0)
    (hv : ((P.sec k).var b).u.getD P.L 0 = 0) (hw : ((P.sec k).var b).v.getD P.L 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hdet : 0 < lineDet (P.vecs k ∘ f) x) :
    let u := P.vecs k ∘ f
    |squareDens P k f p b 4 (1 - t) x| ≤
      (max 1 |1 - t| ^ 2 * 9) *
        (pairNorm (lineQ u x) (toVec P.L ((P.sec k).var b).u)
          (toVec P.L ((P.sec k).var b).v) ^ 2 * wgt u p x *
          Real.exp (-(gap u x / 2))) := by
  let u := P.vecs k ∘ f
  let Q := lineQ u x
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  obtain ⟨hpd, hR, hS⟩ := line_geometry hx hdet
  have hvg : v (Fin.last P.L) = 0 := by simp only [v, toVec, Fin.val_last, hv, Int.cast_zero]
  have hwg : w (Fin.last P.L) = 0 := by simp only [w, toVec, Fin.val_last, hw, Int.cast_zero]
  have hfactor := squared_factor_le hpd hvg hwg (show 0 ≤ gap u x from hS) (t - 1)
  have h := density_half_decay (wgt_nonneg p hx hdet)
    (mul_nonneg (sq_nonneg (max 1 |t - 1|)) (sq_nonneg (pairNorm Q v w)))
    hR ht hfactor (square_half_decay (show 0 ≤ gap u x from hS))
  rw [squareDens_eq P k f p b t x hs₀ hs₁ hl hm ha hb,
    abs_sub_comm (1 : ℝ) t]
  exact h.trans_eq (by ring)

/-- Both numerators of a checked fast label of a square are the numerator `b`. -/
private theorem square_fast_numerator {P : Prob} {k K : ℕ} {c : FastLab NumSquare}
    {b : Fin ((P.sec k).N + (P.sec k).M)} (hK : (P.sec k).K = K)
    (hb : (P.sec k).N ≤ (b : ℕ)) (hd : dgt c.key b = 4)
    (hline : c.num.lineOk P K k = true) (hlen : c.bs.length = 2)
    (heq : c.bs.getD 0 0 = c.bs.getD 1 0) :
    c.bs = [(b : ℕ), (b : ℕ)] := by
  simp only [NumLab.lineOk, FastLab.num, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at hline
  obtain ⟨-, -, hon, hoff⟩ := hline
  have hbK : (b : ℕ) < K := hK ▸ b.isLt
  have hnot : (b : ℕ) ∉ c.on := fun hm => (not_lt_of_ge hb) (Nat.le_of_ble_eq_true (hon _ hm).1)
  have hc : cntL b c.bs = 2 := by
    rcases hoff b hbK with hm | hz
    · exact (hnot (RegCert.any_beq hm)).elim
    · have := Nat.eq_of_beq_eq_true hz
      omega
  cases hbs : c.bs with
  | nil => simp [hbs] at hlen
  | cons j l =>
    cases hl : l with
    | nil => simp [hbs, hl] at hlen
    | cons j' l' =>
      have hn : l' = [] := by
        simpa only [hbs, hl, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] using hlen
      subst l'
      have h : j = j' := by simpa [hbs, hl] using heq
      subst j'
      by_cases hj : j = (b : ℕ)
      · simp [hj]
      · simp [hbs, hl, cntL, hj, Nat.beq_eq] at hc

/-- The Boolean ordering check gives a strictly increasing list. -/
private theorem incr_pairwise : ∀ {l : List ℕ}, incr l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | _ :: _, h => by
    simp only [incr, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
    exact .cons h.1 (incr_pairwise h.2)

/-- The ordered fast list is the ordered list of positive packed line digits. -/
private theorem square_fast_lines {P : Prob} {k K : ℕ} {c : FastLab NumSquare}
    (hK : (P.sec k).K = K) (hline : c.num.lineOk P K k = true) :
    c.on = ((List.range (P.sec k).N).filter fun i => Nat.blt 6 (dgt c.key i)) := by
  simp only [NumLab.lineOk, FastLab.num, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at hline
  obtain ⟨-, hi, hon, hoff⟩ := hline
  apply (incr_pairwise hi).eq_of_mem_iff (List.pairwise_lt_range.filter _)
  intro i
  simp only [List.mem_filter, List.mem_range, Nat.blt_eq]
  refine ⟨fun hm => ⟨Nat.le_of_ble_eq_true (hon _ hm).1, Nat.le_of_ble_eq_true (hon _ hm).2.1⟩, ?_⟩
  rintro ⟨hiN, hiD⟩
  have hiK : i < K := hK ▸ (show i < (P.sec k).N + (P.sec k).M by omega)
  rcases hoff i hiK with hm | hz
  · exact RegCert.any_beq hm
  · have := Nat.eq_of_beq_eq_true hz
    omega

/-- Transport along equal ordered line lists preserves the squared integral. -/
private theorem square_integral_fast {P : Prob} {k : ℕ} {c : FastLab NumSquare}
    {b : Fin ((P.sec k).N + (P.sec k).M)}
    (hon : c.on = ((List.range (P.sec k).N).filter fun i => Nat.blt 6 (dgt c.key i))) (z : ℝ) :
    ∃ f : Fin c.on.length ↪ Fin (P.sec k).N, (∀ i, (f i : ℕ) = c.on[i.val]) ∧
      (∀ i : Fin c.on.length, fastPower (asNumOne c) i = dgt c.key (f i) - 6) ∧
      (∫ x in orth (Fin (selected (P.sec k) c.key).length),
        squareDens P k (lineEmb (P.sec k) c.key)
          (fun i => dgt c.key (lineEmb (P.sec k) c.key i) - 6) b 4 z x) =
        ∫ x in orth (Fin c.on.length),
          squareDens P k f (fun i => fastPower (asNumOne c) i) b 4 z x := by
  let f₀ := lineEmb (P.sec k) c.key
  let p₀ (i : Fin (selected (P.sec k) c.key).length) := dgt c.key (f₀ i) - 6
  have hmap : c.on = (selected (P.sec k) c.key).map Fin.val := by
    rw [hon, selected]
    change _ = List.map Fin.val (List.filter
      ((fun i : ℕ => Nat.blt 6 (dgt c.key i)) ∘ Fin.val) (List.finRange (P.sec k).N))
    rw [← List.filter_map, List.map_coe_finRange_eq_range]
  have hlen : c.on.length = (selected (P.sec k) c.key).length :=
    (congrArg List.length hmap).trans (List.length_map _)
  let σ := finCongr hlen
  let f := σ.toEmbedding.trans f₀
  have hf (i : Fin c.on.length) : (f i : ℕ) = c.on[i.val] := by
    have h := List.getElem_of_eq hmap (i := i.val) i.isLt
    rw [List.getElem_map] at h
    exact h.symm
  have hp (i : Fin c.on.length) : fastPower (asNumOne c) i = p₀ (σ i) := by
    change fastPower (asNumOne c) i = dgt c.key (f i) - 6
    rw [hf, fastPower, List.getD_eq_getElem _ _ i.isLt]
  refine ⟨f, hf, hp, ?_⟩
  let E := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)
  have hpre : E ⁻¹' orth (Fin (selected (P.sec k) c.key).length) = orth (Fin c.on.length) := by
    ext x
    change x ∘ σ.symm ∈ orth _ ↔ x ∈ orth _
    simp only [mem_orth, Function.comp_apply]
    exact ⟨fun hx i => by simpa using hx (σ i), fun hx i => hx (σ.symm i)⟩
  have hE : MeasurePreserving E volume volume :=
    volume_preserving_arrowCongr' σ (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  rw [← hE.setIntegral_preimage_emb E.measurableEmbedding
    (squareDens P k f₀ p₀ b 4 z) (orth _), hpre]
  apply setIntegral_congr_fun measurableSet_orth
  intro x _
  change squareDens P k f₀ p₀ b 4 z (x ∘ σ.symm) = _
  have hext : ext P k f₀ (x ∘ σ.symm) = ext P k f x := by
    unfold ext
    exact (mellinZeroExtend_reindex _ _ _).symm
  rw [squareDens, squareDens, hext]
  congr 1
  rw [← σ.prod_comp (fun i => (x ∘ σ.symm) i ^ (p₀ i - 1) * ((p₀ i - 1).factorial : ℝ)⁻¹)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, ← hp]

/-- **The explicit bound** of a certificate for a squared numerator holds for all `t ≥ 0`, up to
the square of `max 1 |1 - t|`. -/
theorem abs_le_square :
    ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R : ℕ) (e : Lab) (q Dd : ℕ)
      (c : FastLab NumSquare), Fam L secs k K D R c.key →
      squareOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R c.key e = true →
      0 < Dd → q ≤ 2 * Dd → squareBoundOk ⟨L, -1, 0, secs⟩ K k q Dd c = true →
      ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K c.key F t) →
        ∀ t : ℝ, 0 ≤ t → |F t| ≤ c.B * max 1 |1 - t| ^ 2 := by
  intro L secs k K D R e q Dd c hfam hsq hDd _ hfast F hF t ht
  let P : Prob := ⟨L, 0, -1, secs⟩
  obtain ⟨bn, hbn, hlines, -⟩ := squareOk_data (show squareOk (P.sec k) P.L R c.key e = true
    from hsq)
  obtain ⟨hb, hbK, hd, -, ha, hv, hw⟩ := squareLines_num hlines
  let b : Fin ((P.sec k).N + (P.sec k).M) := ⟨bn, hbK⟩
  have hm := squareLines_line hlines
  simp only [squareBoundOk, Bool.and_eq_true] at hfast
  obtain ⟨⟨⟨⟨⟨hlen, heq⟩, hreg⟩, hline⟩, hgeo⟩, hsum⟩ := hfast
  have hbs := square_fast_numerator (P := P) (b := b) hfam.hK hb hd hline
    (Nat.eq_of_beq_eq_true hlen) (Nat.eq_of_beq_eq_true heq)
  have hon := square_fast_lines (P := P) hfam.hK hline
  have hj : c.bs.getD 0 0 = (b : ℕ) := by rw [hbs]; rfl
  rw [hj] at hreg hsum
  have hz : 1 - t ∈ Set.Iic (1 : ℝ) := sub_le_self _ ht
  have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot := nhdsWithin_neBot_of_mem hz
  have hvalue : F t = ∫ x in orth (Fin (selected (P.sec k) c.key).length),
      squareDens P k (lineEmb (P.sec k) c.key)
        (fun i => dgt c.key (lineEmb (P.sec k) c.key i) - 6) b 4 (1 - t) x :=
    Complex.ofReal_injective
      (tendsto_nhds_unique (hF t ht) (isLim_square_integral hfam hsq b hbn t ht))
  obtain ⟨f, hf, hpf, hchange⟩ := square_integral_fast (P := P) (b := b) hon (1 - t)
  rw [hvalue, hchange]
  have hp (i : Fin c.on.length) : 1 ≤ fastPower (asNumOne c) i := by
    rw [hpf]
    have hi : (f i : ℕ) ∈ c.on := by rw [hf]; exact List.getElem_mem i.isLt
    have hi' := (show ∀ j : ℕ, j ∈ c.on → 6 < dgt c.key j from by
      intro j hj
      rw [hon, List.mem_filter, Nat.blt_eq] at hj
      exact hj.2) (f i) hi
    omega
  let T (o : NumSquare) := o.terms P.L c.on.length (c.num.V P k)
    ((P.sec k).var b).u ((P.sec k).var b).v
  change c.geo P k = true at hgeo
  change (match c.sum q Dd 1 T with
    | some a => Nat.ble (9 * a * 2 ^ powSum c) (c.B * unit * facProd c.lab * 2 ^ (2 * L + 2))
    | none => false) = true at hsum
  split at hsum
  · next a hsum' =>
    let G (x : Fin c.on.length → ℝ) := pairNorm (lineSum P.L c.on.length (c.num.V P k) x)
      (toVec P.L ((P.sec k).var b).u) (toVec P.L ((P.sec k).var b).v) ^ 2
    have hdet (x : Fin c.on.length → ℝ) (hx : ∀ i, 0 < x i) :
        0 < (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det :=
      det_pos_of_base (exists_base_of_geoF hgeo) hx
    have hint := certified_shell_integral hgeo hDd hsum' (G := G) fun r hr x hx =>
      square_pairing_region hx (hdet x hx) (List.all_eq_true.mp hreg r hr)
    have hbound := integral_of_half_decay (P := P) (c := c) (b := (P.sec k).var b) (n := 2)
      (C := max 1 |1 - t| ^ 2 * 9) (by positivity) (ofUnit_nonneg a) hf hp
      (fun i => hfam.b ((P.sec k).lines (f i))) hgeo
      (fun x hx => square_density_bound (P := P) (f := f) rfl rfl
        (fun i => hfam.shell.shell.line (f i))
        (fun i => ⟨hfam.b ((P.sec k).lines (f i)), (hm (f i)).2⟩)
        ha (hfam.b b) hv hw ht (mem_orth.mp hx)
        (by rw [lineDet, lineQ_eq_fast (c := asNumOne c) hf]; exact hdet x (mem_orth.mp hx))) hint
    refine hbound.trans ?_
    rw [mul_assoc, mul_comm (c.B : ℝ)]
    exact mul_le_mul_of_nonneg_left (certificate_arithmetic (Nat.le_of_ble_eq_true hsum))
      (by positivity)
  · simp at hsum

/-- The linear factor is bounded by the pairing norms and the linear gap polynomial. -/
private theorem simple_factor_le {L m : ℕ} {u : Fin m → Fin (L + 1) → ℝ}
    {x : Fin m → ℝ} {v w : Fin (L + 1) → ℝ} (hp : (loopBlock (lineQ u x)).PosDef)
    (hv : v (Fin.last L) = 0) (hw : w (Fin.last L) = 0) (hS : 0 ≤ gap u x) (s : ℝ) :
    let Q := lineQ u x
    |2 * loopPair Q v w - s * (centerVal Q v * centerVal Q w)| ≤
      max 1 |s| * pairNorm Q v w * (2 + gap u x) := by
  let Q := lineQ u x
  let A := pairNorm Q v w
  have hp' : |loopPair Q v w| ≤ A := abs_loopPair_le (isSymm_sum_vecMulVec u x) hp v w
  have hc : |centerVal Q v * centerVal Q w| ≤ A * gap u x :=
    abs_BB_le_mass_gap u x v w hp hv hw hS
  refine (affine_abs_le (loopPair Q v w) (centerVal Q v * centerVal Q w) s).trans ?_
  have h : (4 * |loopPair Q v w| + 2 * |centerVal Q v * centerVal Q w|) / 2 ≤
      A * (2 + gap u x) := by linarith only [hp', hc]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left h (zero_le_one.trans (le_max_left 1 |s|))

/-- Half the exponential absorbs the linear numerator polynomial with constant two. -/
private theorem linear_half_decay (S : ℝ) :
    (2 + S) * Real.exp (-S) ≤ 2 * Real.exp (-(S / 2)) := by
  have h : 2 + S ≤ 2 * Real.exp (S / 2) := by linarith [Real.add_one_le_exp (S / 2)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The affine density at dimension four is bounded by the pairing norms and half the decay. -/
private theorem one_density_bound {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {b : Fin ((P.sec k).N + (P.sec k).M)}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1) (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2)
    (ha : ((P.sec k).var b).a = 0) (hb : ((P.sec k).var b).b = 0)
    (hv : ((P.sec k).var b).u.getD P.L 0 = 0) (hw : ((P.sec k).var b).v.getD P.L 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hdet : 0 < lineDet (P.vecs k ∘ f) x) :
    let u := P.vecs k ∘ f
    |labDens P k f p (some b) 4 (1 - t) x| ≤
      (max 1 |1 - t| ^ 1 * 2) *
        (pairNorm (lineQ u x) (toVec P.L ((P.sec k).var b).u)
          (toVec P.L ((P.sec k).var b).v) ^ 1 * wgt u p x *
          Real.exp (-(gap u x / 2))) := by
  let u := P.vecs k ∘ f
  let Q := lineQ u x
  let v := toVec P.L ((P.sec k).var b).u
  let w := toVec P.L ((P.sec k).var b).v
  obtain ⟨hpd, hR, hS⟩ := line_geometry hx hdet
  have hvg : v (Fin.last P.L) = 0 := by simp only [v, toVec, Fin.val_last, hv, Int.cast_zero]
  have hwg : w (Fin.last P.L) = 0 := by simp only [w, toVec, Fin.val_last, hw, Int.cast_zero]
  have hfactor := simple_factor_le hpd hvg hwg (show 0 ≤ gap u x from hS) (1 - t)
  have h := density_half_decay (wgt_nonneg p hx hdet)
    (mul_nonneg (zero_le_one.trans (le_max_left 1 |1 - t|)) (pairNorm_nonneg Q v w))
    hR ht hfactor (linear_half_decay (gap u x))
  rw [(labDens_eq P k m f p t x hs₀ hs₁ hx hl hm).2 b ha hb]
  have heq : 2 * loopPair Q v w - centerVal Q v * centerVal Q w +
      t * (centerVal Q v * centerVal Q w) =
      2 * loopPair Q v w - (1 - t) * (centerVal Q v * centerVal Q w) := by ring
  change |wgt u p x * _ * Real.exp (-gap u x - t * schur Q)| ≤ _
  rw [heq, pow_one, pow_one]
  exact h.trans_eq (by ring)

/-- A region using combinations bounds the product of the two pairing norms. -/
private theorem one_pairing_region {L m : ℕ} {V : List (List ℤ)} {v w : List ℤ}
    {o : PAlt} {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    (hdet : 0 < (loopBlock (GaussCert.lineQ L m V x)).det) (h : repOk L m V v w o = true) :
    |pairNorm (lineSum L m V x) (toVec L v) (toVec L w) ^ 1| ≤
      lval (extY m x) (loopBlock (GaussCert.lineQ L m V x)).det (o.terms L m V v w) := by
  cases o with
  | mono => simp [repOk] at h
  | rep cv cw =>
    rw [repOk, Bool.and_eq_true] at h
    change |pairNorm (GaussCert.lineQ L m V x) (toVec L v) (toVec L w) ^ 1| ≤ _
    rw [pow_one, abs_of_nonneg (pairNorm_nonneg _ _ _), pairNorm, PAlt.terms, lval_mul]
    exact mul_le_mul (sqrt_loopPair_le_rhoL hx (extY_val x) hdet h.1 _)
      (sqrt_loopPair_le_rhoL hx (extY_val x) hdet h.2 _) (Real.sqrt_nonneg _)
      (lval_nonneg hdet.le _)

/-- **The explicit bound** of a certificate for a simple numerator, by the pairings alone, holds
for all `t ≥ 0`, up to the factor `max 1 |1 - t|`. -/
theorem abs_le_one_of_pairings :
    ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R : ℕ) (e : Lab) (q Dd : ℕ)
      (c : FastLab PAlt), Fam L secs k K D R c.key →
      labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R c.key e = true →
      0 < Dd → q ≤ 2 * Dd → oneBoundOk ⟨L, -1, 0, secs⟩ K k q Dd c = true →
      ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K c.key F t) →
        ∀ t : ℝ, 0 ≤ t → |F t| ≤ c.B * max 1 |1 - t| := by
  intro L secs k K D R e q Dd c hfam hlab hDd _ hfast F hF t ht
  let P : Prob := ⟨L, 0, -1, secs⟩
  simp only [oneBoundOk, Bool.and_eq_true] at hfast
  obtain ⟨⟨⟨⟨⟨hlen, hlt⟩, hreg⟩, hline⟩, hgeo⟩, hsum⟩ := hfast
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (Nat.eq_of_beq_eq_true hlen)
  have hj' : c.bs.getD 0 0 = j := by rw [hj]; rfl
  rw [hj'] at hlt hreg hsum
  let b : Fin ((P.sec k).N + (P.sec k).M) :=
    ⟨j, hfam.hK.symm ▸ Nat.le_of_ble_eq_true hlt⟩
  change c.geo P k = true at hgeo
  obtain ⟨f, hf, hil⟩ := fastIsLab (P := P) (c := asNumOne c) (b := b) hfam.hK hline hj hlab
  obtain ⟨m, g, p, b', hil', hmap, hlim⟩ :=
    exists_limit L secs k K D R c.key e hfam.shell hfam.b hfam.fine hfam.hK hfam.hk hfam.rank hlab
  have heq := numerator_of_negative hil' (hil.num b rfl).1
  subst b'
  have hn : numOk (P.sec k) P.L c.key e = true := by
    simp only [labOk, Bool.and_eq_true] at hlab
    exact hlab.1.2
  have hbe : e.b = some (b : ℕ) := hmap.symm
  have hab := numerator_constant_zero hlab hbe
  have hcomps : ((P.sec k).var b).u.getD P.L 0 = 0 ∧
      ((P.sec k).var b).v.getD P.L 0 = 0 := by
    simp only [numOk, hbe, Bool.and_eq_true, decide_eq_true_eq] at hn
    tauto
  have hvalue := limit_eq_integral ht (hF t ht) (hlim (1 - t) (sub_le_self _ ht)).2
  rw [hvalue, integral_reindex hil' hil 4 (1 - t)]
  let T (o : PAlt) := o.terms P.L c.on.length (c.num.V P k)
    ((P.sec k).var b).u ((P.sec k).var b).v
  change (match c.sum q Dd 1 T with
    | some a => Nat.ble (2 * a * 2 ^ powSum c) (c.B * unit * facProd c.lab * 2 ^ (2 * L + 1))
    | none => false) = true at hsum
  split at hsum
  · next a hsum' =>
    let G (x : Fin c.on.length → ℝ) := pairNorm (lineSum P.L c.on.length (c.num.V P k) x)
      (toVec P.L ((P.sec k).var b).u) (toVec P.L ((P.sec k).var b).v) ^ 1
    have hdet (x : Fin c.on.length → ℝ) (hx : ∀ i, 0 < x i) :
        0 < (loopBlock (lineSum P.L c.on.length (c.num.V P k) x)).det :=
      det_pos_of_base (exists_base_of_geoF hgeo) hx
    have hint := certified_shell_integral hgeo hDd hsum' (G := G) fun r hr x hx =>
      one_pairing_region hx (hdet x hx) (List.all_eq_true.mp hreg r hr)
    have hbound := integral_of_half_decay (P := P) (c := c) (b := (P.sec k).var b) (n := 1)
      (C := max 1 |1 - t| ^ 1 * 2) (by positivity) (ofUnit_nonneg a) hf hil.one_le
      (fun i => hfam.b ((P.sec k).lines (f i))) hgeo
      (fun x hx => one_density_bound (P := P) (f := f) rfl rfl
        (fun i => hfam.shell.shell.line (f i))
        (fun i => ⟨hfam.b ((P.sec k).lines (f i)), (checked_line hlab (f i)).2⟩)
        hab (hfam.b b) hcomps.1 hcomps.2 ht (mem_orth.mp hx)
        (by rw [lineDet, lineQ_eq_fast (c := asNumOne c) hf]; exact hdet x (mem_orth.mp hx))) hint
    refine hbound.trans ?_
    rw [pow_one, mul_assoc, mul_comm (c.B : ℝ)]
    exact mul_le_mul_of_nonneg_left (certificate_arithmetic (Nat.le_of_ble_eq_true hsum))
      (by positivity)
  · simp at hsum

end

end QED.FourLoop.Ends

end
