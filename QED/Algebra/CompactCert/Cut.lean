/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.CompactCert.Reduction
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact certificates modulo a power of the second variable

For a family with two variables `x`, `y` a certificate may be cut: all polynomials are kept only
modulo `y^E`, where `E` is the number of powers of `y` in the box. The numbers in the bank are then
much shorter. The conclusion is an identity with a remainder:

`q Σ t_l I(l) - Σ N_m I(M_m) = y^E (Σ_l h_l I(l) - Σ_a r_a I(a))`,

where `h_l` is the part of `q t_l` from `y^E` on, divided by `y^E` (`Poly3.high`), the second sum is
over the columns `a` of the certificate, and `r_a` is a polynomial in `x` alone (`Box.rem`): the
coefficients of `y` in the column times the coefficients of `y^(E-1)` in the multipliers. The
coefficient `r_a` vanishes if no entry of the column contains `y` (`Box.rem_eq_zero`).
The main result is `QED.Algebra.CompactCert.CutChecks.reduction_rows`.

If `y` is the distance of the dimension from 4, and the integrals on the right side have poles of
order at most `p`, then the right side is of order `y^(E-p)`. This is proved in
`QED.Algebra.CompactCert.CutBound`.
-/

@[expose] public section

namespace QED.Algebra.CompactCert

open Finset

/-! ### Boxes with two variables -/

section

variable {K : Type*} [CommRing K]

/-- With one power of the third variable the value does not depend on this variable. -/
theorem boxSum_one (D E : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (x y z z' : K) :
    boxSum D E 1 a x y z = boxSum D E 1 a x y z' := by
  simp [boxSum]

/-- A box with one more power of `x`, in which the coefficients vanish. -/
theorem boxSum_ext0 (D E : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (x y z : K) :
    boxSum (D + 1) E 1 (fun i j k => if i < D then a i j k else 0) x y z =
      boxSum D E 1 a x y z := by
  unfold boxSum
  refine sum_congr rfl fun k _ => congrArg (· * z ^ k) (sum_congr rfl fun j _ =>
    congrArg (· * y ^ j) ?_)
  rw [sum_range_succ]
  beta_reduce
  rw [ite_eq_right (lt_irrefl D), Int.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]

/-- The highest power of `y` is split off. -/
theorem boxSum_split (D E : ℕ) (a : ℕ → ℕ → ℕ → ℤ) (h : ∀ i j, a i j 1 = 0) (x y z : K) :
    boxSum D (E + 1) (1 + 1) a x y z =
      boxSum D E 1 a x y z + y ^ E * ∑ i ∈ range D, (a i E 0 : K) * x ^ i := by
  unfold boxSum
  rw [sum_range_succ, sum_range_one, sum_range_one, sum_range_succ]
  simp only [h, Int.cast_zero, zero_mul, sum_const_zero, add_zero, pow_zero, mul_one]
  ring

end

/-! ### The arithmetic -/

section

variable {P : Box}

/-- The modulus of the cut arithmetic. -/
def Box.cutMod (P : Box) : ℕ := 2 ^ (str1 P.W P.D * P.E)

theorem Box.cut_M : P.cut.M = P.cutMod := Nat.one_shiftLeft _

theorem Box.cut_M2 : P.cut.M2 = 2 * P.cutMod := by
  rw [← Box.cut_M]; rfl

/-- The coefficients of `y^(E-1)` in the polynomial read off from `g`, as a polynomial in `x`. -/
def Box.top {K : Type*} [CommRing K] (P : Box) (g : ℕ) (x : K) : K :=
  ∑ i ∈ range P.D, (P.coeff g i (P.E - 1) 0 : K) * x ^ i

theorem Box.bias_le (h : P.ok = true) (hF : P.F = 1) : P.cfg.bias ≤ P.cutMod := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hW : 0 < P.W := by omega
  have hs1 : 0 < str1 P.W P.D := Nat.mul_pos hW (Nat.succ_pos _)
  have hs2 : 0 < str2 P.W P.D P.E := Nat.mul_pos hs1 (Nat.succ_pos _)
  have hJ : 2 ^ (P.H - 1) < 2 ^ P.W := Nat.pow_lt_pow_right one_lt_two (by omega)
  have h1 := rep_mul_lt hs1 (Box.ones_mul_lt (P := P) hW hJ).1 P.E
  have e : P.cfg.bias = rep (str1 P.W P.D) P.E * (rep P.W P.D * 2 ^ (P.H - 1)) := by
    change (1 <<< P.H.pred) * (rep P.W P.D * (rep (str1 P.W P.D) P.E *
      rep (str2 P.W P.D P.E) P.F)) = _
    rw [Nat.one_shiftLeft, hF, rep_eq hs2 1, sum_range_one, mul_zero, pow_zero,
      Nat.pred_eq_sub_one]
    ring
  rw [e]
  exact h1.le

/-- `norm g` is the value at the large point plus the modulus, also for the cut arithmetic. -/
theorem Box.cut_norm_eq (h : P.ok = true) (hF : P.F = 1) (g : ℕ) : ((P.cut.norm g : ℕ) : ℤ) =
    P.val g ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) + P.cutMod := by
  have h1 := Box.norm_eq h g
  have h2 := Box.bias_le h hF
  have e1 : P.cut.norm g = (P.cfg.mask &&& g) + (P.cutMod - P.cfg.bias) := by
    rw [← Box.cut_M]; rfl
  have h3 : P.cfg.bias ≤ P.mod := by
    obtain ⟨hH, hHW⟩ := Box.pos h
    have hJ : 2 ^ (P.H - 1) < 2 ^ P.W := Nat.pow_lt_pow_right one_lt_two (by omega)
    have h4 := (Box.ones_mul_lt (P := P) (by omega) hJ).2.2.le
    have e : P.cfg.bias = 2 ^ (P.H - 1) * ones P.W P.D P.E P.F := by
      change (1 <<< P.H.pred) * _ = _
      rw [Nat.one_shiftLeft]; rfl
    rwa [e]
  have e2 : P.cfg.norm g = (P.cfg.mask &&& g) + (P.mod - P.cfg.bias) := by
    rw [← Box.M_eq]; rfl
  rw [e2, Nat.cast_add, Nat.cast_sub h3] at h1
  rw [e1, Nat.cast_add, Nat.cast_sub h2]
  linarith

theorem Box.cut_norm_le (h : P.ok = true) (hF : P.F = 1) (g : ℕ) : P.cut.norm g ≤ P.cut.M2 := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hW : 0 < P.W := by omega
  have hs1 : 0 < str1 P.W P.D := Nat.mul_pos hW (Nat.succ_pos _)
  have hs2 : 0 < str2 P.W P.D P.E := Nat.mul_pos hs1 (Nat.succ_pos _)
  have hJ : 2 ^ P.H - 1 < 2 ^ P.W :=
    lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (by omega))
  have h1 := rep_mul_lt hs1 (Box.ones_mul_lt (P := P) hW hJ).1 P.E
  have e : P.cfg.mask = rep (str1 P.W P.D) P.E * (rep P.W P.D * (2 ^ P.H - 1)) := by
    change (1 <<< P.H).pred * (rep P.W P.D * (rep (str1 P.W P.D) P.E *
      rep (str2 P.W P.D P.E) P.F)) = _
    rw [Nat.one_shiftLeft, hF, rep_eq hs2 1, sum_range_one, mul_zero, pow_zero,
      Nat.pred_eq_sub_one]
    ring
  have h2 : P.cfg.mask &&& g ≤ P.cutMod := Nat.and_le_left.trans (e ▸ h1.le)
  have h3 : P.cut.comp ≤ P.cutMod := by
    have : P.cut.comp = P.cut.M - P.cfg.bias := rfl
    rw [this, Box.cut_M]; exact Nat.sub_le _ _
  rw [Box.cut_M2, two_mul]
  exact Nat.add_le_add h2 h3

theorem Box.cut_fn_modEq (a v : ℕ) (hv : v ≤ P.cut.M2) :
    (((P.cut.fn a).fn v : ℕ) : ℤ) ≡ P.affV a * v [ZMOD P.cutMod] := by
  have hM : ((P.cut.M2 : ℕ) : ℤ) = 2 * P.cutMod := by rw [Box.cut_M2]; push_cast; ring
  have hs : ((P.cut.M2 - v : ℕ) : ℤ) = 2 * P.cutMod - v := by rw [Nat.cast_sub hv, hM]
  have hp : (P.cut.pos a : ℤ) - (P.cut.neg a : ℤ) = P.affV a := Box.pos_sub_neg a
  have key : ((P.cut.pos a * v + P.cut.neg a * (P.cut.M2 - v) : ℕ) : ℤ) ≡ P.affV a * v
      [ZMOD P.cutMod] := by
    rw [← hp, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hs]
    refine (Int.modEq_iff_dvd.2 ⟨-(2 * (P.cut.neg a : ℤ)), ?_⟩)
    ring
  rw [Cfg.fn_eq]; exact key

/-- The sum over the entries, modulo the modulus of the cut arithmetic. -/
theorem Box.cut_dot_modEq (h : P.ok = true) (hF : P.F = 1) (cw v : ℕ → ℕ) :
    ∀ n e, ((dot (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) n e : ℕ) : ℤ) ≡
      ((ents n e).map fun u => P.affV (cw u.1) * P.val (v u.2) ((2 : ℤ) ^ P.W)
        (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E)).sum [ZMOD P.cutMod]
  | 0, e => by simp [dot, ents]
  | n + 1, e => by
    have ih := Box.cut_dot_modEq h hF cw v n (eNext e)
    have e1 : dot (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) (n + 1) e =
      term (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) e +
        dot (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) n (eNext e) := rfl
    rw [e1, term_eq, Nat.cast_add, ents, List.map_cons, List.sum_cons]
    refine Int.ModEq.add ((Box.cut_fn_modEq _ _ (Box.cut_norm_le h hF _)).trans ?_) ih
    rw [Box.cut_norm_eq h hF]
    refine Int.modEq_iff_dvd.2 ⟨-P.affV (cw (eCode e)), ?_⟩
    ring

/-- The remainder of a column: the coefficients of `y` of its entries times the coefficients of
`y^(E-1)` of the multipliers. -/
def Box.rem {K : Type*} [CommRing K] (P : Box) (cw v : ℕ → ℕ) (a : ℕ) (x : K) : K :=
  ((cEnts a).map fun u => (affC (cw u.1) 32 : K) * P.top (v u.2) x).sum

/-- A column without the variable `y` has no remainder. -/
theorem Box.rem_eq_zero {K : Type*} [CommRing K] {cw v : ℕ → ℕ} {a : ℕ}
    (h : ∀ u ∈ cEnts a, affC (cw u.1) 32 = 0) (x : K) : P.rem cw v a x = 0 :=
  List.sum_eq_zero fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    rw [h u hu, Int.cast_zero, zero_mul]

theorem Box.tot_third (hF : P.F = 1) {cw : ℕ → ℕ} (h3 : ∀ a, affC (cw a) 48 = 0) (v : ℕ → ℕ)
    (l : List (ℕ × ℕ)) (i j : ℕ) : P.tot cw v l i j 1 = 0 := by
  refine List.sum_eq_zero fun w hw => ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
  have e : ∀ i j, ext P.D P.E P.F (P.coeff (v u.2)) i j 1 = 0 := fun i j => by
    rw [ext, hF, ite_eq_right (by omega)]
  simp only [affMul, h3, sh0, sh1, e, ite_self, mul_zero, zero_mul, add_zero]

theorem Box.sum_tot_top {K : Type*} [CommRing K] (hE : 1 ≤ P.E) (hF : P.F = 1) {cw : ℕ → ℕ}
    (h3 : ∀ a, affC (cw a) 48 = 0) (v : ℕ → ℕ) (x : K) : ∀ l : List (ℕ × ℕ),
    ∑ i ∈ range (P.D + 1), (P.tot cw v l i P.E 0 : K) * x ^ i =
      (l.map fun u => (affC (cw u.1) 32 : K) * P.top (v u.2) x).sum
  | [] => by simp [Box.tot]
  | u :: l => by
    have ih := Box.sum_tot_top hE hF h3 v x l
    have e : ∀ i, P.tot cw v (u :: l) i P.E 0 =
        affC (cw u.1) 32 * (if i < P.D then P.coeff (v u.2) i (P.E - 1) 0 else 0) +
          P.tot cw v l i P.E 0 := fun i => by
      have e0 : ∀ i, ext P.D P.E P.F (P.coeff (v u.2)) i P.E 0 = 0 := fun i => by
        rw [ext, ite_eq_right (by omega)]
      have e1 : ext P.D P.E P.F (P.coeff (v u.2)) i (P.E - 1) 0 =
          if i < P.D then P.coeff (v u.2) i (P.E - 1) 0 else 0 := by
        rw [ext]
        by_cases hi : i < P.D
        · rw [ite_eq_left hi, ite_eq_left ⟨hi, by omega, by omega⟩]
        · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]
      rw [Box.tot, List.map_cons, List.sum_cons, ← Box.tot]
      refine congrArg (· + _) ?_
      simp only [affMul, h3, sh0, sh1, e0, ite_self, mul_zero, zero_mul, add_zero, zero_add,
        ite_eq_right (show P.E ≠ 0 by omega), e1]
    simp only [e, Int.cast_add, Int.cast_mul, add_mul, sum_add_distrib]
    rw [ih, List.map_cons, List.sum_cons, sum_range_succ, ite_eq_right (lt_irrefl P.D),
      Int.cast_zero, mul_zero, zero_mul, add_zero, Box.top, mul_sum]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [ite_eq_left (mem_range.1 hi), mul_assoc]

/-- The sum over a column is a polynomial in the smaller box plus `y^E` times the remainder. -/
theorem Box.column_eq {K : Type*} [CommRing K] (hE : 1 ≤ P.E) (hF : P.F = 1) {cw : ℕ → ℕ}
    (h3 : ∀ a, affC (cw a) 48 = 0) (v : ℕ → ℕ) (a : ℕ) (x y z : K) :
    ((cEnts a).map fun u => aff (cw u.1) x y z * P.val (v u.2) x y z).sum =
      boxSum (P.D + 1) P.E 1 (P.tot cw v (cEnts a)) x y z + y ^ P.E * P.rem cw v a x := by
  rw [← Box.boxSum_tot, Box.rem, ← Box.sum_tot_top hE hF h3 v x, hF]
  exact boxSum_split _ _ _ (Box.tot_third hF h3 v _) x y z

/-- **Soundness of the cut arithmetic.** If `colOk` accepts a column, then the sum over its entries
of the affine form times the polynomial read off from the bank is `y^E` times the remainder of the
column. -/
theorem colOk_cut (h : P.ok = true) (hE : 1 ≤ P.E) (hF : P.F = 1) {cw : ℕ → ℕ}
    (hc : ∀ a, codeOk (cw a) = true) (h3 : ∀ a, affC (cw a) 48 = 0) (v : ℕ → ℕ) {a : ℕ}
    (hcol : colOk P.cut (fun a => P.cut.fn (cw a)) v a = true) {K : Type*} [CommRing K]
    (x y z : K) : ((cEnts a).map fun u => aff (cw u.1) x y z * P.val (v u.2) x y z).sum =
      y ^ P.E * P.rem cw v a x := by
  obtain ⟨hH, hHW⟩ := Box.pos h
  have hd : ((dot (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) (cLen a)
      (cEnt a) : ℕ) : ℤ) ≡ 0 [ZMOD P.cutMod] := by
    have h1 := Nat.eq_of_beq_eq_true hcol
    have h2 : dot (fun a => P.cut.fn (cw a)) (fun i => P.cut.norm (v i)) (cLen a) (cEnt a) %
      P.cut.M = 0 := h1
    rw [Box.cut_M] at h2
    exact Int.modEq_zero_iff_dvd.2 (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero h2))
  have h4 := Int.modEq_zero_iff_dvd.1
    ((Box.cut_dot_modEq h hF cw v (cLen a) (cEnt a)).symm.trans hd)
  have hpow : ((2 : ℤ) ^ str1 P.W P.D) ^ P.E = (P.cutMod : ℤ) := by
    unfold Box.cutMod; push_cast; rw [pow_mul]
  have h5 : (2 : ℤ) ^ (P.W * (P.D + 1) * P.E * 1) ∣
      boxSum (P.D + 1) P.E 1 (P.tot cw v (cEnts a)) ((2 : ℤ) ^ P.W)
        (2 ^ (P.W * (P.D + 1))) (2 ^ (P.W * (P.D + 1) * P.E)) := by
    have h6 : (P.cutMod : ℤ) ∣ ((cEnts a).map fun u => aff (cw u.1) ((2 : ℤ) ^ P.W)
      (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) * P.val (v u.2) ((2 : ℤ) ^ P.W)
      (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E)).sum := h4
    rw [Box.column_eq hE hF h3, hpow, dvd_add_left (Dvd.intro _ rfl)] at h6
    rw [boxSum_one _ _ _ _ _ _ ((2 : ℤ) ^ str2 P.W P.D P.E), mul_one]
    have e : ((P.cutMod : ℕ) : ℤ) = 2 ^ (P.W * (P.D + 1) * P.E) := by
      unfold Box.cutMod; push_cast; rfl
    rw [e] at h6
    exact h6
  have hlen : (cEnts a).length ≤ 255 := by
    rw [cEnts, length_ents]
    exact Nat.le_of_lt_succ (Nat.mod_lt a (by norm_num : 0 < 256))
  have hsmall : ∀ i j k, 2 * |P.tot cw v (cEnts a) i j k| < 2 ^ P.W := fun i j k => by
    have b := Box.abs_tot_le h hc v i j k (cEnts a)
    have hp : (0 : ℤ) < 2 ^ (P.H - 1) := pow_pos two_pos _
    have b1 : ((cEnts a).length : ℤ) * (128 * 2 ^ (P.H - 1)) ≤ 255 * (128 * 2 ^ (P.H - 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    have b2 : (2 : ℤ) ^ (P.H - 1 + 16) ≤ 2 ^ P.W := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_add] at b2
    norm_num at b2
    linarith
  have h6 := eq_zero_of_dvd (fun i _ j _ k _ => hsmall i j k) h5
  have h7 : boxSum (P.D + 1) P.E 1 (P.tot cw v (cEnts a)) x y z = 0 := by
    rw [boxSum_congr x y z h6, boxSum_zero]
  rw [Box.column_eq hE hF h3, h7, zero_add]

end

/-! ### The left side of the result -/

section

variable {K : Type*} [CommRing K]

/-- The part of a polynomial below `y^E`. -/
def Poly3.low (E : ℕ) (p : Poly3) : Poly3 := p.filter fun u => u.2.1 < E

/-- The part of a polynomial from `y^E` on, divided by `y^E`. -/
def Poly3.high (E : ℕ) (p : Poly3) : Poly3 :=
  (p.filter fun u => E ≤ u.2.1).map fun u => (u.1, u.2.1 - E, u.2.2)

theorem Poly3.eval_split (E : ℕ) (x y z : K) : ∀ p : Poly3,
    p.eval x y z = (p.low E).eval x y z + y ^ E * (p.high E).eval x y z
  | [] => by simp [Poly3.eval, Poly3.low, Poly3.high]
  | u :: p => by
    have ih := eval_split E x y z p
    have e : ∀ (u) (p : Poly3), Poly3.eval (u :: p) x y z =
      (u.2.2.2 : K) * x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1 + Poly3.eval p x y z := fun u p => by
        simp [Poly3.eval]
    rcases lt_or_ge u.2.1 E with h | h
    · have e1 : Poly3.low E (u :: p) = u :: Poly3.low E p := by simp [Poly3.low, h]
      have e2 : Poly3.high E (u :: p) = Poly3.high E p := by simp [Poly3.high, h]
      rw [e1, e2, e, e, ih, add_assoc]
    · have e1 : Poly3.low E (u :: p) = Poly3.low E p := by simp [Poly3.low, h]
      have e2 : Poly3.high E (u :: p) = (u.1, u.2.1 - E, u.2.2) :: Poly3.high E p := by
        simp [Poly3.high, h]
      have e3 : y ^ u.2.1 = y ^ E * y ^ (u.2.1 - E) := by rw [← pow_add, Nat.add_sub_cancel' h]
      rw [e1, e2, e, e, ih]
      simp only [e3]
      ring

theorem Poly3.norm_low (E : ℕ) : ∀ p : Poly3, (p.low E).norm ≤ p.norm
  | [] => le_rfl
  | u :: p => by
    have ih := norm_low E p
    rcases lt_or_ge u.2.1 E with h | h
    · have e1 : Poly3.low E (u :: p) = u :: Poly3.low E p := by simp [Poly3.low, h]
      rw [e1, norm_cons, norm_cons]; omega
    · have e1 : Poly3.low E (u :: p) = Poly3.low E p := by simp [Poly3.low, h]
      rw [e1, norm_cons]; omega

/-- The check `cutOk` identifies the polynomial read off from `g`: it is the part of `q p` below
`y^E`. -/
theorem cutOk_sound {P : Box} (hP : P.ok = true) (hF : P.F = 1) {q p : Poly3} {a g : ℕ}
    (hq : q.degLe a 255 0 = true)
    (h : cutOk P (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a p g = true)
    (x y z : K) : P.val g x y z =
      q.eval x y z * p.eval x y z - y ^ P.E * ((q.mul p).high P.E).eval x y z := by
  have h' : (Nat.blt a P.D && (p.degLe (P.D - 1 - a) 255 0 &&
      (Nat.blt (4 * (q.norm * p.norm)) (1 <<< P.W) &&
        Nat.beq (Int.natAbs ((P.cut.norm g : ℤ) - q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E) *
          p.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) % P.cut.M) 0))) = true := h
  simp only [Bool.and_eq_true, Nat.blt_eq, Poly3.degLe_iff, Nat.one_shiftLeft, Nat.beq_eq] at h'
  obtain ⟨ha, hp, hn, hz⟩ := h'
  rw [Poly3.degLe_iff] at hq
  have hz := Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero hz)
  have hdeg : ∀ u ∈ (q.mul p).low P.E, u.1 < P.D ∧ u.2.1 < P.E ∧ u.2.2.1 < 1 := by
    intro u hu
    obtain ⟨hu, hE⟩ := List.mem_filter.1 hu
    have hE := of_decide_eq_true hE
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    have := hq v hv
    have := hp w hw
    simp only at hE ⊢
    omega
  set r := (q.mul p).low P.E with hr
  set d : ℕ → ℕ → ℕ → ℤ := fun i j k => P.coeff g i j k + -1 * r.coef i j k with hd
  have hsumZ : ∀ x y z : ℤ, boxSum P.D P.E 1 d x y z =
      P.val g x y z - r.eval x y z := fun x y z => by
    rw [hd, boxSum_add, boxSum_smul, Poly3.boxSum_coef x y z _ hdeg, Box.val, hF]
    push_cast; ring
  have hbig : (2 : ℤ) ^ (P.W * (P.D + 1) * P.E * 1) ∣
      boxSum (P.D + 1) P.E 1 (fun i j k => if i < P.D then d i j k else 0) ((2 : ℤ) ^ P.W)
        (2 ^ (P.W * (P.D + 1))) (2 ^ (P.W * (P.D + 1) * P.E)) := by
    rw [boxSum_ext0, boxSum_one _ _ _ _ _ _ ((2 : ℤ) ^ str2 P.W P.D P.E), hsumZ]
    have e : (2 : ℤ) ^ (P.W * (P.D + 1) * P.E * 1) = (P.cutMod : ℤ) := by
      rw [mul_one]; unfold Box.cutMod; push_cast; rfl
    have e2 : ((2 : ℤ) ^ (P.W * (P.D + 1))) ^ P.E = (P.cutMod : ℤ) := by
      rw [← pow_mul, ← e, mul_one]
    rw [Poly3.at2_eq, Poly3.at2_eq, ← Poly3.eval_mul, Box.cut_norm_eq hP hF, Box.cut_M,
      Poly3.eval_split P.E, show ((2 : ℤ) ^ str1 P.W P.D) ^ P.E = (P.cutMod : ℤ) from e2] at hz
    rw [e]
    obtain ⟨t, ht⟩ := hz
    exact ⟨t - 1 + ((q.mul p).high P.E).eval ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D)
      (2 ^ str2 P.W P.D P.E), by
        change P.val g ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) -
          r.eval ((2 : ℤ) ^ P.W) (2 ^ str1 P.W P.D) (2 ^ str2 P.W P.D P.E) = _
        linear_combination ht⟩
  obtain ⟨hH, hHW⟩ := Box.pos hP
  have hsmall : ∀ i j k, 2 * |if i < P.D then d i j k else 0| < 2 ^ P.W := by
    intro i j k
    split_ifs
    · have h1 := Box.abs_coeff_le hP g i j k
      have h2 := Poly3.abs_coef_le i j k r
      have h2' : ((r.norm : ℕ) : ℤ) ≤ ((q.norm * p.norm : ℕ) : ℤ) := by
        rw [← Poly3.norm_mul]; exact_mod_cast Poly3.norm_low P.E (q.mul p)
      have h3 : (4 : ℤ) * ((q.norm * p.norm : ℕ) : ℤ) < 2 ^ P.W := by exact_mod_cast hn
      have h4 : (2 : ℤ) ^ (P.H - 1 + 16) ≤ 2 ^ P.W := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at h4
      norm_num at h4
      have h5 : |d i j k| ≤ |P.coeff g i j k| + |r.coef i j k| := by
        rw [hd]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [neg_one_mul, abs_neg]
      have h6 : (0 : ℤ) < 2 ^ (P.H - 1) := pow_pos two_pos _
      linarith
    · simp
  have h0 := eq_zero_of_dvd (fun i _ j _ k _ => hsmall i j k) hbig
  have h1 : boxSum P.D P.E 1 d x y z = P.val g x y z - r.eval x y z := by
    rw [hd, boxSum_add, boxSum_smul, Poly3.boxSum_coef x y z _ hdeg, Box.val, hF]
    push_cast; ring
  rw [← boxSum_ext0, boxSum_congr x y z h0, boxSum_zero] at h1
  rw [← Poly3.eval_mul, Poly3.eval_split P.E x y z (q.mul p), sub_eq_zero.1 h1.symm]
  ring

/-- The contribution of the rows of the target. -/
theorem sideCut_sound {P : Box} (hP : P.ok = true) (hF : P.F = 1) {N o : ℕ} {keys v : ℕ → ℕ}
    {q : Poly3} {a : ℕ} (hq : q.degLe a 255 0 = true) (ts : List Term) (I : (Fin N → ℤ) → K)
    (x y z : K) : ∀ (l : List (List ℤ × Poly3)) (i : ℕ), sideCut P N o keys v
        (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a l i = true →
      ((List.range l.length).map fun j => P.val (v (i + j)) x y z *
          rowSum ts (opOf N (keys (i + j))) I x y z (idx N (keys (i + j)))).sum =
        (l.map fun u => (q.eval x y z * u.2.eval x y z -
          y ^ P.E * ((q.mul u.2).high P.E).eval x y z) * rowSum ts o I x y z (vec N u.1)).sum
  | [], _, _ => by simp
  | u :: l, i, h => by
    have h' : (((shOk 6 N u.1 && Nat.beq (keys i) (o * lim N + shPack u.1)) &&
      cutOk P (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a u.2 (v i)) &&
      sideCut P N o keys v (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a l
        (i + 1)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    have ih := sideCut_sound hP hF hq ts I x y z l (i + 1) h4
    obtain ⟨e1, e2⟩ := key_eq (o := o) h1
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih, List.map_map, add_zero, h2, e1, e2, cutOk_sound hP hF hq h3]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun j _ => ?_))
    simp only [Function.comp_apply, Nat.succ_eq_add_one, show i + (j + 1) = i + 1 + j from
      Nat.add_right_comm i j 1]

end

/-! ### Use of a cut certificate -/

section

variable {P : Box} {m N : ℕ} {rels : List Term} {zs : List ℕ} {codes rows : Tree} {f : ℕ → ℕ}
  {an : Tree} {ls : Layers} {rest : Tree} {q : Poly3} {a : ℕ} {tg : List (List ℤ × Poly3)}
  {M R n : ℕ} {ms : (ℕ → ℕ) → Bool}

theorem sum_map_sub {α K : Type*} [CommRing K] (f g : α → K) :
    ∀ l : List α, (l.map fun u => f u - g u).sum = (l.map f).sum - (l.map g).sum
  | [] => by simp
  | u :: l => by
    rw [List.map_cons, List.sum_cons, sum_map_sub f g l, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    ring

/-- What the kernel checks for a cut certificate. The data are those of `Checks`; the exponent of
`x` in `q` is at most `a`, and the polynomials do not contain the third variable. The arithmetic is
modulo `y^E`, where `E` is the number of powers of `y` in the box `P`. -/
structure CutChecks (P : Box) (m N : ℕ) (rels : List Term) (zs : List ℕ) (codes rows : Tree)
    (f : ℕ → ℕ) (an : Tree) (ls : Layers) (rest : Tree) (q : Poly3) (a : ℕ)
    (tg : List (List ℤ × Poly3)) (M R n : ℕ) (ms : (ℕ → ℕ) → Bool) : Prop where
  /-- The sizes and the templates. -/
  small : smallCut P m N rels codes rows q a tg.length M R = true
  /-- The columns cancel modulo `y^E`, and the first rows carry the two sides of the result. -/
  arith : arithOkC P.cut codes f an ls rest R (fun v => sideCut P N 1 (rows.get fun k => k) v
    (q.at2 P.W (str1 P.W P.D) (str2 P.W P.D P.E)) q.norm a tg 0 && ms v) = true
  /-- The entries of the columns are entries of the relations. -/
  link : (colsOf ls rest).all (linkCol N (units N ++ rels) zs (rows.get fun k => k)
    (codes.get fun a => a) R) = true
  /-- The number of entries of the columns. -/
  count_cols : (colsOf ls rest).sum cLen = n
  /-- The number of entries of the relations. -/
  count_rows : rows.sum (kept N (units N ++ rels) zs) = n
  /-- The labels of the columns differ. -/
  labels : sortedL (CompactCert.labels (colsOf ls rest)) 0 = true

/-- The combination of integrals in the remainder of a cut certificate, for the multipliers `v`. The
integrals are those of the target and the labels of the columns. Their coefficients are explicit
polynomials, those of the columns in `x` alone. -/
noncomputable def cutRem {K : Type*} [CommRing K] (P : Box) (N : ℕ) (codes : Tree)
    (cols : List ℕ) (q : Poly3) (tg : List (List ℤ × Poly3)) (v : ℕ → ℕ) (I : (Fin N → ℤ) → K)
    (x y z : K) : K :=
  (tg.map fun u => ((q.mul u.2).high P.E).eval x y z * I (vec N u.1)).sum -
    (cols.map fun w => P.rem (codes.get fun a => a) v w x * I (idx N (cLab w))).sum

theorem CutChecks.facts (h : CutChecks P m N rels zs codes rows f an ls rest q a tg M R n ms) :
    opsOk rels = true ∧ P.ok = true ∧ 1 ≤ P.E ∧ P.F = 1 := by
  have hs := h.small
  simp only [smallCut, smallOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1, hs.2.2.1, hs.2.2.2⟩

/-- A function which satisfies the relations at **all** index vectors, and vanishes at all index
vectors in the listed sectors, may be used in the certificate. -/
theorem CutChecks.solves {K : Type*} [CommRing K]
    (h : CutChecks P m N rels zs codes rows f an ls rest q a tg M R n ms)
    {I : (Fin N → ℤ) → K} {x y z : K} (hrel : ∀ o, 2 ≤ o → ∀ n, rowSum rels o I x y z n = 0)
    (hzero : ∀ n, ZeroAt zs n → I n = 0) : Solves rels zs rows (tg.length + M) R I x y z := by
  have hs := h.small
  rw [smallCut, Bool.and_eq_true] at hs
  exact solves_of_small hs.1 hrel hzero

/-- **Use of a cut certificate.** If the checks pass, there are multipliers `v`, which do not depend
on `I`, such that `q Σ t_l I(l)` minus the sum over the rows of the masters is `y^E` times the
combination `cutRem` of integrals, for every `I` which satisfies the relations at the rows of the
certificate and vanishes in the listed sectors. -/
theorem CutChecks.reduction_rows
    (h : CutChecks P m N rels zs codes rows f an ls rest q a tg M R n ms) :
    ∃ v : ℕ → ℕ, ms v = true ∧ ∀ {K : Type*} [CommRing K] (I : (Fin N → ℤ) → K) (x y z : K),
      Solves rels zs rows (tg.length + M) R I x y z →
      q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum -
        ((List.range M).map fun j => P.val (v (tg.length + j)) x y z *
          rowSum (units N ++ rels) (opOf N (keysOf rows (tg.length + j))) I x y z
            (idx N (keysOf rows (tg.length + j)))).sum =
        y ^ P.E * cutRem P N codes (colsOf ls rest).toList q tg v I x y z := by
  obtain ⟨hops, hP, hE, hF⟩ := h.facts
  obtain ⟨hs, harith, hlink, hc1, hc2, hlab⟩ := h
  rw [smallCut, Bool.and_eq_true, Bool.and_eq_true] at hs
  obtain ⟨hs, hthird, -⟩ := hs
  have hL := linked_of hs hlink hc1 hc2 hlab
  simp only [smallOk, Bool.and_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨-, hlen⟩, hdeg⟩, -⟩ := hs
  have h3 : ∀ i, affC (codes.get (fun a => a) i) 48 = 0 := fun i => by
    obtain ⟨w, hw, e⟩ := codes.get_of_all hthird i
    have hw : dig w 48 = 32768 := Nat.eq_of_beq_eq_true hw
    rw [e, affC, hw]; rfl
  obtain ⟨vals, harith, hside⟩ := arithOkC_sound harith fun a ha =>
    ⟨dec_of_link (hL.link a ha), fun u hu => (hL.entry ha hu).1⟩
  rw [Bool.and_eq_true] at hside
  obtain ⟨htg, hms⟩ := hside
  refine ⟨vals, hms, fun {K} _ I x y z hI => ?_⟩
  obtain ⟨hrel, hzero⟩ := hI
  have h1 := hL.transpose I x y z hzero fun i => P.val (vals i) x y z
  have hT : codes.get P.cut.fn = fun i => P.cut.fn (codes.get (fun a => a) i) := by
    funext i; exact codes.get_map _ i
  rw [hT] at harith
  have h0 : ((colsOf ls rest).toList.map fun a => ((cEnts a).map fun u =>
      aff (codes.get (fun a => a) u.1) x y z * P.val (vals u.2) x y z).sum *
        I (idx N (cLab a))).sum = y ^ P.E * ((colsOf ls rest).toList.map fun w =>
          P.rem (codes.get fun a => a) vals w x * I (idx N (cLab w))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [colOk_cut hP hE hF hL.codes h3 vals (harith a ha) x y z, mul_assoc]
  rw [h0] at h1
  -- split the rows
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlen
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.map_map, List.map_map] at h1
  have e1 := sideCut_sound hP hF hdeg (units N ++ rels) I x y z tg 0 htg
  simp only [zero_add] at e1
  have e3 : (List.map ((fun i => P.val (vals i) x y z * rowSum (units N ++ rels)
      (opOf N (keysOf rows i)) I x y z (idx N (keysOf rows i))) ∘
      fun j => tg.length + M + j) (List.range r)).sum = 0 := by
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    have hj := List.mem_range.1 hj
    simp only [Function.comp_apply]
    rw [hrel _ (by omega) (by omega), mul_zero]
  have e5 : (List.map (fun i => P.val (vals i) x y z * rowSum (units N ++ rels)
      (opOf N (keysOf rows i)) I x y z (idx N (keysOf rows i))) (List.range tg.length)).sum = _ :=
    e1
  rw [e3, e5, add_zero] at h1
  simp only [(rowSum_units hops I x y z _).2] at h1
  have h2 : (tg.map fun u => (q.eval x y z * u.2.eval x y z -
      y ^ P.E * ((q.mul u.2).high P.E).eval x y z) * -I (vec N u.1)).sum =
      y ^ P.E * (tg.map fun u => ((q.mul u.2).high P.E).eval x y z * I (vec N u.1)).sum -
        q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← sum_map_sub]
    exact congrArg List.sum (List.map_congr_left fun u _ => by ring)
  rw [h2] at h1
  rw [cutRem, mul_sub, h1]
  simp only [Function.comp_def]
  ring

/-- **Use of a cut certificate, with packed coefficients.** The coefficient of the master `u.1` is
the polynomial `P.val u.2`, whose coefficients are the digits of the number `u.2` (`Box.coeff`). -/
theorem CutChecks.reduction_packed {ms : List (List ℤ × ℕ)}
    (h : CutChecks P m N rels zs codes rows f an ls rest q a tg ms.length R n fun v =>
      packOk N 0 (rows.get fun k => k) v ms tg.length) :
    ∃ v : ℕ → ℕ, ∀ {K : Type*} [CommRing K] (I : (Fin N → ℤ) → K) (x y z : K),
      Solves rels zs rows (tg.length + ms.length) R I x y z →
      q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum -
        (ms.map fun u => P.val u.2 x y z * I (vec N u.1)).sum =
        y ^ P.E * cutRem P N codes (colsOf ls rest).toList q tg v I x y z := by
  obtain ⟨v, hms, h1⟩ := h.reduction_rows
  refine ⟨v, fun {K} _ I x y z hI => ?_⟩
  rw [← h1 I x y z hI]
  refine congrArg _ (Eq.symm ?_)
  refine (packOk_sound P (units N ++ rels) I x y z ms tg.length hms).trans ?_
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [(rowSum_units h.facts.1 I x y z _).1]

/-- **Use of a cut certificate, without the coefficients of the masters.** If the checks pass, there
are integer polynomials `N_m` (read off from the numbers `v (T + m)`, where `T` is the length of
`tg`) such that `q Σ t_l I(l) - Σ N_m I(M_m)` is `y^E` times the combination `cutRem`. -/
theorem CutChecks.reduction_exists {ms : List (List ℤ)}
    (h : CutChecks P m N rels zs codes rows f an ls rest q a tg ms.length R n fun _ =>
      unitOk N 0 (rows.get fun k => k) ms tg.length) :
    ∃ v : ℕ → ℕ, ∀ {K : Type*} [CommRing K] (I : (Fin N → ℤ) → K) (x y z : K),
      Solves rels zs rows (tg.length + ms.length) R I x y z →
      q.eval x y z * (tg.map fun u => u.2.eval x y z * I (vec N u.1)).sum -
        ((List.range ms.length).map fun j => P.val (v (tg.length + j)) x y z *
          I (vec N (ms.getD j []))).sum =
        y ^ P.E * cutRem P N codes (colsOf ls rest).toList q tg v I x y z := by
  obtain ⟨v, hms, h1⟩ := h.reduction_rows
  refine ⟨v, fun {K} _ I x y z hI => ?_⟩
  rw [← h1 I x y z hI]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun j hj => ?_))
  have e := unitOk_sound (units N ++ rels) I x y z ms tg.length hms j (List.mem_range.1 hj)
  rw [keysOf, e, (rowSum_units h.facts.1 I x y z _).1]

end

end QED.Algebra.CompactCert
