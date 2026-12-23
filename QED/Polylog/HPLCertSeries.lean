/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertCoef
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reflective HPL integrals: truncated logarithmic series

A series `∑_{k ≤ M} tᵏ Pₖ(log t)`, with `Pₖ` a polynomial with coefficients in `HplCertK`, is stored
as the list of its `Pₖ`. `QED.Polylog.HPL.HplCertExp M f S` says that `S` has `M + 1` entries and
`f t = S(t) + O(tᴹ √t)` on `(0, 1/2)`. This file gives the computable operations on series and
their effect on `f`: sums, constant multiples, products with `t` and with a geometric series, and
termwise integration of `h t / t`, whose constant is fixed by the regularized limit.
-/

@[expose] public section

open Real Set Filter Topology QED.Algebra.IBPCert

namespace QED.Polylog.HPL

/-! ### Polynomials as coefficient lists -/

section Horner

variable {α : Type*}

/-- The value at `x` of the polynomial with coefficients `l`, each of value `v a`. -/
noncomputable def hplCertEval (v : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: l => v a + x * hplCertEval v x l

/-- Coefficientwise sum. -/
def hplCertZip (f : α → α → α) : List α → List α → List α
  | [], l => l
  | a :: k, [] => a :: k
  | a :: k, b :: l => f a b :: hplCertZip f k l

theorem hplCertEval_zip {v : α → ℝ} {f : α → α → α} (hf : ∀ a b, v (f a b) = v a + v b) (x : ℝ) :
    ∀ k l, hplCertEval v x (hplCertZip f k l) = hplCertEval v x k + hplCertEval v x l
  | [], l => by simp [hplCertZip, hplCertEval]
  | a :: k, [] => by simp [hplCertZip, hplCertEval]
  | a :: k, b :: l => by
    simp only [hplCertZip, hplCertEval, hf, hplCertEval_zip hf x k l]; ring

theorem length_hplCertZip (f : α → α → α) : ∀ k l,
    (hplCertZip f k l).length = max k.length l.length
  | [], l => by simp [hplCertZip]
  | a :: k, [] => by simp [hplCertZip]
  | a :: k, b :: l => by simp [hplCertZip, length_hplCertZip f k l, Nat.succ_max_succ]

theorem hplCertEval_map {v : α → ℝ} {f : α → α} {c : ℝ} (hf : ∀ a, v (f a) = c * v a) (x : ℝ) :
    ∀ l, hplCertEval v x (l.map f) = c * hplCertEval v x l
  | [] => by simp [hplCertEval]
  | a :: l => by simp only [List.map_cons, hplCertEval, hf, hplCertEval_map hf x l]; ring

theorem hplCertEval_replicate {v : α → ℝ} {a : α} (ha : v a = 0) (x : ℝ) (l : List α) :
    ∀ n, hplCertEval v x (List.replicate n a ++ l) = x ^ n * hplCertEval v x l
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, hplCertEval, hplCertEval_replicate ha x l n, ha]
    ring

end Horner

/-- A polynomial in the logarithm. -/
abbrev HplCertL := List HplCertK

/-- A truncated series in `t` whose coefficients are polynomials in `log t`. -/
abbrev HplCertS := List HplCertL

namespace HplCertL

/-- The value at `log t = y`. -/
noncomputable def val (y : ℝ) (P : HplCertL) : ℝ := hplCertEval HplCertK.val y P

/-- The sum. -/
def add (P Q : HplCertL) : HplCertL := hplCertZip HplCertK.add P Q

theorem val_add (y : ℝ) (P Q : HplCertL) : (add P Q).val y = P.val y + Q.val y :=
  hplCertEval_zip HplCertK.val_add y P Q

/-- The product by a constant. -/
def mul (c : HplCertK) (P : HplCertL) : HplCertL := P.map (HplCertK.mul c)

theorem val_mul (y : ℝ) (c : HplCertK) (P : HplCertL) : (mul c P).val y = c.val * P.val y :=
  hplCertEval_map (HplCertK.val_mul c) y P

/-- The product by a rational number. -/
def smul (q : HplCertQ) (P : HplCertL) : HplCertL := P.map (HplCertK.smul q)

theorem val_smul (y : ℝ) (q : HplCertQ) (P : HplCertL) : (smul q P).val y = q.val * P.val y :=
  hplCertEval_map (HplCertK.val_smul q) y P

/-- Whether every coefficient vanishes. -/
def isZero (P : HplCertL) : Bool := P.all HplCertK.isZero

theorem val_eq_zero (y : ℝ) : ∀ {P : HplCertL}, P.isZero = true → P.val y = 0
  | [], _ => rfl
  | a :: P, h => by
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    have := val_eq_zero y (P := P) h.2
    simp only [val] at this ⊢
    rw [hplCertEval, HplCertK.val_eq_zero h.1, this, mul_zero, zero_add]

/-- The polynomial over `ℝ`. -/
noncomputable def toPoly : HplCertL → Polynomial ℝ
  | [] => 0
  | a :: P => Polynomial.C a.val + Polynomial.X * toPoly P

theorem eval_toPoly (y : ℝ) : ∀ P : HplCertL, (toPoly P).eval y = P.val y
  | [] => by simp [toPoly, val, hplCertEval]
  | a :: P => by
    have := eval_toPoly y P
    simp only [val] at this ⊢
    simp [toPoly, hplCertEval, this]

/-- The antiderivative `∑ aᵢ yⁱ⁺¹ / (i + 1)`, divided by `yʲ⁺¹`, for coefficients starting at
the index `j`. -/
def int0 : ℕ → HplCertL → HplCertL
  | _, [] => []
  | j, a :: P => HplCertK.smul ⟨1, j⟩ a :: int0 (j + 1) P

theorem hasDerivAt_int0 (y : ℝ) : ∀ (j : ℕ) (P : HplCertL),
    HasDerivAt (fun y => y ^ (j + 1) * (int0 j P).val y) (y ^ j * P.val y) y
  | j, [] => by simpa [int0, val, hplCertEval] using hasDerivAt_const y (0 : ℝ)
  | j, a :: P => by
    have h1 := (hasDerivAt_pow (j + 1) y).mul_const (HplCertK.smul ⟨1, j⟩ a).val
    have h2 := h1.add (hasDerivAt_int0 y (j + 1) P)
    have e : (fun y => y ^ (j + 1) * (int0 j (a :: P)).val y) =
        (fun y => y ^ (j + 1) * (HplCertK.smul ⟨1, j⟩ a).val) +
          fun y => y ^ (j + 1 + 1) * (int0 (j + 1) P).val y := by
      funext z
      simp only [int0, val, hplCertEval, Pi.add_apply]; ring
    rw [e]
    refine h2.congr_deriv ?_
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [val, hplCertEval, HplCertK.val_smul, HplCertQ.val, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The solution `D` of `(k + 1) D + D' = P`, for coefficients starting at the index `j`. -/
def solve (k : ℕ) : ℕ → HplCertL → HplCertL
  | _, [] => []
  | j, a :: P =>
    let r := solve k (j + 1) P
    HplCertK.smul ⟨1, k⟩ (HplCertK.add a (HplCertK.smul ⟨Int.negSucc j, 0⟩ (r.headD []))) :: r

theorem hasDerivAt_solve (k : ℕ) (y : ℝ) : ∀ (j : ℕ) (P : HplCertL),
    HasDerivAt (fun y => y ^ j * (solve k j P).val y)
      (y ^ j * P.val y - (k + 1) * (y ^ j * (solve k j P).val y) +
        j * ((solve k j P).headD []).val * y ^ (j - 1)) y
  | j, [] => by simpa [solve, val, hplCertEval] using hasDerivAt_const y (0 : ℝ)
  | j, a :: P => by
    set r := solve k (j + 1) P with hr
    set d := HplCertK.smul ⟨1, k⟩ (HplCertK.add a (HplCertK.smul ⟨Int.negSucc j, 0⟩
      (r.headD []))) with hd
    have hs : solve k j (a :: P) = d :: r := rfl
    have hdv : ((k : ℝ) + 1) * d.val = a.val - (j + 1) * (r.headD []).val := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [hd, HplCertK.val_smul, HplCertK.val_add, HplCertK.val_smul]
      simp only [HplCertQ.val, Int.cast_negSucc]
      push_cast
      field_simp
      ring
    have h2 := ((hasDerivAt_pow j y).mul_const d.val).add (hasDerivAt_solve k y (j + 1) P)
    have e : (fun y => y ^ j * (solve k j (a :: P)).val y) =
        (fun y => y ^ j * d.val) + fun y => y ^ (j + 1) * r.val y := by
      funext z
      simp only [hs, val, hplCertEval, Pi.add_apply]; ring
    rw [e]
    refine h2.congr_deriv ?_
    rw [← hr]
    simp only [hs, val, hplCertEval, List.headD_cons, Nat.add_sub_cancel]
    push_cast
    linear_combination (y ^ j) * hdv

end HplCertL

namespace HplCertS

/-- The value of a series at `t`. -/
noncomputable def val (t : ℝ) (S : HplCertS) : ℝ := hplCertEval (HplCertL.val (log t)) t S

@[simp] theorem val_nil (t : ℝ) : val t [] = 0 := rfl

theorem val_cons (t : ℝ) (P : HplCertL) (S : HplCertS) :
    val t (P :: S) = P.val (log t) + t * val t S := rfl

/-- The sum. -/
def add (S T : HplCertS) : HplCertS := hplCertZip HplCertL.add S T

theorem val_add (t : ℝ) (S T : HplCertS) : (add S T).val t = S.val t + T.val t :=
  hplCertEval_zip (HplCertL.val_add _) t S T

/-- The product by a constant. -/
def mul (c : HplCertK) (S : HplCertS) : HplCertS := S.map (HplCertL.mul c)

theorem val_mul (t : ℝ) (c : HplCertK) (S : HplCertS) : (mul c S).val t = c.val * S.val t :=
  hplCertEval_map (HplCertL.val_mul _ c) t S

/-- The product by a rational number. -/
def smul (q : HplCertQ) (S : HplCertS) : HplCertS := S.map (HplCertL.smul q)

theorem val_smul (t : ℝ) (q : HplCertQ) (S : HplCertS) : (smul q S).val t = q.val * S.val t :=
  hplCertEval_map (HplCertL.val_smul _ q) t S

/-- The product by `t`, truncated, with first coefficient `P`. -/
def shift (P : HplCertL) : HplCertS → HplCertS
  | [] => []
  | Q :: S => P :: shift Q S

theorem length_shift : ∀ (P : HplCertL) (S : HplCertS), (shift P S).length = S.length
  | _, [] => rfl
  | _, Q :: S => by simp [shift, length_shift Q S]

theorem val_shift : ∀ (P : HplCertL) (S : HplCertS), ∃ R : HplCertL, ∀ t,
    (shift P S).val t = P.val (log t) + t * S.val t - t ^ S.length * R.val (log t)
  | P, [] => ⟨P, fun t => by simp [shift]⟩
  | P, Q :: S => by
    obtain ⟨R, hR⟩ := val_shift Q S
    refine ⟨R, fun t => ?_⟩
    simp only [shift, val_cons, hR t, List.length_cons, pow_succ]
    ring

/-- The product by `α / (1 - β t)`, truncated; `P` is the preceding coefficient of the result. -/
def geom (α β : HplCertQ) (P : HplCertL) : HplCertS → HplCertS
  | [] => []
  | Q :: S =>
    let R := HplCertL.add (HplCertL.smul α Q) (HplCertL.smul β P)
    R :: geom α β R S

theorem length_geom (α β : HplCertQ) : ∀ (P : HplCertL) (S : HplCertS),
    (geom α β P S).length = S.length
  | _, [] => rfl
  | _, Q :: S => by simp [geom, length_geom α β _ S]

theorem val_geom (α β : HplCertQ) : ∀ (P : HplCertL) (S : HplCertS), ∃ R : HplCertL, ∀ t,
    (1 - β.val * t) * (geom α β P S).val t =
      α.val * S.val t + β.val * P.val (log t) - t ^ S.length * R.val (log t)
  | P, [] => ⟨HplCertL.smul β P, fun t => by simp [geom, HplCertL.val_smul]⟩
  | P, Q :: S => by
    obtain ⟨R, hR⟩ := val_geom α β (HplCertL.add (HplCertL.smul α Q) (HplCertL.smul β P)) S
    refine ⟨R, fun t => ?_⟩
    have h := hR t
    simp only [HplCertL.val_add, HplCertL.val_smul] at h
    simp only [geom, val_cons, List.length_cons, pow_succ, HplCertL.val_add, HplCertL.val_smul]
    linear_combination t * h

/-- Termwise integrals of `tᵏ Pₖ(log t)` for `k ≥ 1`. -/
def intTail : ℕ → HplCertS → HplCertS
  | _, [] => []
  | k, P :: S => HplCertL.solve k 0 P :: intTail (k + 1) S

theorem length_intTail : ∀ (k : ℕ) (S : HplCertS), (intTail k S).length = S.length
  | _, [] => rfl
  | k, P :: S => by simp [intTail, length_intTail (k + 1) S]

theorem hasDerivAt_intTail {t : ℝ} (ht : 0 < t) : ∀ (k : ℕ) (S : HplCertS),
    HasDerivAt (fun t => t ^ (k + 1) * (intTail k S).val t) (t ^ k * S.val t) t
  | k, [] => by simpa [intTail] using hasDerivAt_const t (0 : ℝ)
  | k, P :: S => by
    have h0 := (HplCertL.hasDerivAt_solve k (log t) 0 P).comp t (hasDerivAt_log ht.ne')
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, Function.comp_def] at h0
    have h1 := ((hasDerivAt_pow (k + 1) t).mul h0).add (hasDerivAt_intTail ht (k + 1) S)
    have e : (fun t => t ^ (k + 1) * (intTail k (P :: S)).val t) =
        ((fun t => t ^ (k + 1)) * fun t => (HplCertL.solve k 0 P).val (log t)) +
          fun t => t ^ (k + 1 + 1) * (intTail (k + 1) S).val t := by
      funext z
      simp only [intTail, val_cons, Pi.add_apply, Pi.mul_apply]; ring
    rw [e]
    refine h1.congr_deriv ?_
    simp only [val_cons, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The antiderivative of `S(t) / t` with constant `c`. -/
def int (c : HplCertK) : HplCertS → HplCertS
  | [] => []
  | P :: S => (c :: HplCertL.int0 0 P) :: intTail 0 S

theorem length_int (c : HplCertK) (S : HplCertS) : (int c S).length = S.length := by
  cases S <;> simp [int, length_intTail]

theorem hasDerivAt_int (c : HplCertK) (S : HplCertS) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (int c S).val t) (S.val t / t) t := by
  cases S with
  | nil => simpa [int] using hasDerivAt_const t (0 : ℝ)
  | cons P S =>
    have h0 := (HplCertL.hasDerivAt_int0 (log t) 0 P).comp t (hasDerivAt_log ht.ne')
    have h1 := (h0.add (hasDerivAt_intTail ht 0 S)).const_add c.val
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · simp only [val_cons]
      field_simp
    · simp only [int, val_cons, HplCertL.val, hplCertEval, Function.comp_def, Pi.add_apply]
      ring

end HplCertS

/-! ### Error bounds -/

theorem hplCert_bound_L : ∀ (P : HplCertL) (j : ℕ), ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
    |log t| ^ j * |HplCertL.val (log t) P| * √t ≤ C
  | [], j => ⟨0, le_rfl, fun t _ => by simp [HplCertL.val, hplCertEval]⟩
  | a :: P, j => by
    obtain ⟨C, hC, h⟩ := hplCert_bound_L P (j + 1)
    obtain ⟨D, hD, h'⟩ := abs_log_pow_le j (δ := 1 / 2) (by norm_num)
    refine ⟨|a.val| * D + C, by positivity, fun t ht => ?_⟩
    have hs : t ^ (-(1 / 2) : ℝ) * √t = 1 := by
      rw [sqrt_eq_rpow, ← rpow_add ht.1]; norm_num
    have h1 : |log t| ^ j * √t ≤ D := by
      calc |log t| ^ j * √t ≤ D * t ^ (-(1 / 2) : ℝ) * √t :=
            mul_le_mul_of_nonneg_right (h' t ⟨ht.1, by linarith [ht.2]⟩) (sqrt_nonneg _)
        _ = D := by rw [mul_assoc, hs, mul_one]
    have h2 : |HplCertL.val (log t) (a :: P)| ≤ |a.val| + |log t| * |HplCertL.val (log t) P| := by
      rw [← abs_mul]; exact abs_add_le _ _
    calc |log t| ^ j * |HplCertL.val (log t) (a :: P)| * √t
        ≤ |log t| ^ j * (|a.val| + |log t| * |HplCertL.val (log t) P|) * √t := by gcongr
      _ = |a.val| * (|log t| ^ j * √t) + |log t| ^ (j + 1) * |HplCertL.val (log t) P| * √t := by
        ring
      _ ≤ |a.val| * D + C := add_le_add (by gcongr) (h t ht)

theorem hplCert_bound_L0 (P : HplCertL) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
    |HplCertL.val (log t) P| * √t ≤ C := by simpa using hplCert_bound_L P 0

theorem hplCert_bound_S : ∀ S : HplCertS, ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
    |HplCertS.val t S| * √t ≤ C
  | [] => ⟨0, le_rfl, fun t _ => by simp⟩
  | P :: S => by
    obtain ⟨C, hC, h⟩ := hplCert_bound_S S
    obtain ⟨D, hD, h'⟩ := hplCert_bound_L0 P
    refine ⟨D + C, by positivity, fun t ht => ?_⟩
    have h2 : |HplCertS.val t (P :: S)| ≤ |HplCertL.val (log t) P| + |HplCertS.val t S| := by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.2])
    calc |HplCertS.val t (P :: S)| * √t ≤ (|HplCertL.val (log t) P| + |HplCertS.val t S|) * √t := by
          gcongr
      _ ≤ D + C := by rw [add_mul]; exact add_le_add (h' t ht) (h t ht)

/-- `f t = S(t) + O(tᴹ √t)` on `(0, 1/2)`, where `S` has `M + 1` coefficients. -/
def HplCertExp (M : ℕ) (f : ℝ → ℝ) (S : HplCertS) : Prop :=
  S.length = M + 1 ∧ ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |f t - S.val t| ≤ C * (t ^ M * √t)

namespace HplCertExp

variable {M : ℕ} {f g : ℝ → ℝ} {S T : HplCertS}

theorem congr (h : HplCertExp M f S) (hfg : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), g t = f t) :
    HplCertExp M g S := by
  obtain ⟨hl, C, hC, hb⟩ := h
  exact ⟨hl, C, hC, fun t ht => by rw [hfg t ht]; exact hb t ht⟩

theorem add (hf : HplCertExp M f S) (hg : HplCertExp M g T) :
    HplCertExp M (fun t => f t + g t) (S.add T) := by
  obtain ⟨hl, C, hC, hb⟩ := hf
  obtain ⟨hl', D, hD, hb'⟩ := hg
  refine ⟨by simp [HplCertS.add, length_hplCertZip, hl, hl'], C + D, by positivity, fun t ht => ?_⟩
  rw [HplCertS.val_add, add_mul, show f t + g t - (S.val t + T.val t) =
    (f t - S.val t) + (g t - T.val t) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hb t ht) (hb' t ht))

/-- The general step: `g = m f` with `|m| ≤ K`, up to a term of the omitted order. -/
theorem of_factor (hf : HplCertExp M f S) {m n : ℝ → ℝ} {K : ℝ} {R : HplCertL}
    (hT : T.length = S.length) (hm : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |m t| ≤ K)
    (hn : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |n t| ≤ K)
    (hv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      T.val t = m t * S.val t - n t * (t ^ S.length * R.val (log t))) :
    HplCertExp M (fun t => m t * f t) T := by
  obtain ⟨hl, C, hC, hb⟩ := hf
  obtain ⟨D, hD, hb'⟩ := hplCert_bound_L0 R
  have hK : 0 ≤ K := (abs_nonneg _).trans (hm (1 / 4) (by norm_num))
  refine ⟨hT.trans hl, K * C + K * D, by positivity, fun t ht => ?_⟩
  have ht0 := ht.1
  have hs : √t * √t = t := mul_self_sqrt ht0.le
  have h1 : t ^ S.length * |R.val (log t)| ≤ D * (t ^ M * √t) := by
    calc t ^ S.length * |R.val (log t)| = (|R.val (log t)| * √t) * (t ^ M * √t) := by
          rw [hl, pow_succ]; linear_combination (-t ^ M * |R.val (log t)|) * hs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb' t ht) (by positivity)
  rw [hv t ht, show m t * f t - (m t * S.val t - n t * (t ^ S.length * R.val (log t))) =
    m t * (f t - S.val t) + n t * (t ^ S.length * R.val (log t)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos ht0 S.length), add_mul, mul_assoc K C,
    mul_assoc K D]
  exact add_le_add (mul_le_mul (hm t ht) (hb t ht) (abs_nonneg _) hK)
    (mul_le_mul (hn t ht) h1 (by positivity) hK)

theorem const_mul (hf : HplCertExp M f S) (c : ℝ) (hT : T.length = S.length)
    (hv : ∀ t, T.val t = c * S.val t) : HplCertExp M (fun t => c * f t) T :=
  hf.of_factor (R := []) (n := fun _ => c) hT (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    fun t _ => by simp [hv, HplCertL.val, hplCertEval]

theorem mul (hf : HplCertExp M f S) (c : HplCertK) :
    HplCertExp M (fun t => c.val * f t) (S.mul c) :=
  hf.const_mul _ (by simp [HplCertS.mul]) fun t => HplCertS.val_mul t c S

theorem smul (hf : HplCertExp M f S) (q : HplCertQ) :
    HplCertExp M (fun t => q.val * f t) (S.smul q) :=
  hf.const_mul _ (by simp [HplCertS.smul]) fun t => HplCertS.val_smul t q S

theorem shift (hf : HplCertExp M f S) : HplCertExp M (fun t => t * f t) (S.shift []) := by
  obtain ⟨R, hR⟩ := HplCertS.val_shift [] S
  refine hf.of_factor (R := R) (n := fun _ => 1) (K := 1) (HplCertS.length_shift _ _)
    (fun t ht => ?_) (by simp) fun t _ => ?_
  · rw [abs_of_pos ht.1]; linarith [ht.2]
  · rw [hR]; simp [HplCertL.val, hplCertEval]

theorem geom (hf : HplCertExp M f S) (α β : HplCertQ) (hα : |α.val| ≤ 1) (hβ : |β.val| ≤ 1) :
    HplCertExp M (fun t => α.val * (1 - β.val * t)⁻¹ * f t) (S.geom α β []) := by
  obtain ⟨R, hR⟩ := HplCertS.val_geom α β [] S
  have hk : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), 1 / 2 ≤ 1 - β.val * t := fun t ht => by
    have h1 := abs_le.1 hβ
    nlinarith [ht.1, ht.2]
  have hi : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |(1 - β.val * t)⁻¹| ≤ 2 := fun t ht => by
    rw [abs_of_pos (inv_pos.2 (by linarith [hk t ht]))]
    exact (inv_anti₀ (by norm_num) (hk t ht)).trans (by norm_num)
  refine hf.of_factor (R := R) (n := fun t => (1 - β.val * t)⁻¹) (K := 2)
    (HplCertS.length_geom _ _ _ _) (fun t ht => ?_) hi fun t ht => ?_
  · rw [abs_mul]
    exact (mul_le_mul hα (hi t ht) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · have h0 : 1 - β.val * t ≠ 0 := by linarith [hk t ht]
    have h := hR t
    simp only [HplCertL.val, hplCertEval, mul_zero, add_zero] at h
    simp only [HplCertL.val]
    field_simp
    linear_combination h

/-- Padding: `tⁿ f` to order `M + n`. -/
theorem pad (hf : HplCertExp M f S) (n : ℕ) :
    HplCertExp (n + M) (fun t => t ^ n * f t) (List.replicate n [] ++ S) := by
  obtain ⟨hl, C, hC, hb⟩ := hf
  refine ⟨by simp [hl, add_assoc], C, hC, fun t ht => ?_⟩
  have h := hplCertEval_replicate (v := HplCertL.val (log t)) (a := []) rfl t S n
  rw [HplCertS.val, h, ← HplCertS.val, ← mul_sub, abs_mul, abs_of_pos (pow_pos ht.1 n), pow_add]
  calc t ^ n * |f t - S.val t| ≤ t ^ n * (C * (t ^ M * √t)) :=
        mul_le_mul_of_nonneg_left (hb t ht) (pow_pos ht.1 n).le
    _ = _ := by ring

/-- **Termwise integration.** If `f' = h / t`, `h` has the expansion `S`, and `f` tends to a
polynomial in `-log t` with constant term `c`, then `f` has the expansion `S.int c`. -/
theorem int {h : ℝ → ℝ} (hh : HplCertExp M h S) (c : HplCertK)
    (hd : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt f (h t / t) t) {Q : Polynomial ℝ}
    (hQ : Q.eval 0 = c.val)
    (hlim : Tendsto (fun t => f t - Q.eval (-log t)) (𝓝[>] 0) (𝓝 0)) :
    HplCertExp M f (S.int c) := by
  obtain ⟨hl, C, hC, hb⟩ := hh
  refine ⟨(HplCertS.length_int _ _).trans hl, 2 * C, by positivity, ?_⟩
  set E : ℝ → ℝ := fun t => f t - (S.int c).val t with hE
  set B : ℝ → ℝ := fun t => 2 * C * (t ^ M * √t) with hB
  have hdE : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt E ((h t - S.val t) / t) t := fun t ht =>
    ((hd t ht).sub (HplCertS.hasDerivAt_int c S ht.1)).congr_deriv (by ring)
  have hdB : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt B (2 * C * (M * t ^ (M - 1) * √t + t ^ M * (1 / (2 * √t)))) t := fun t ht =>
    ((hasDerivAt_pow M t).mul (hasDerivAt_sqrt ht.1.ne')).const_mul (2 * C)
  have hcmp : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |(h t - S.val t) / t| ≤
      2 * C * (M * t ^ (M - 1) * √t + t ^ M * (1 / (2 * √t))) := fun t ht => by
    have hs : 0 < √t := sqrt_pos.2 ht.1
    have hss : √t * √t = t := mul_self_sqrt ht.1.le
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    refine (hb t ht).trans ?_
    have e : t ^ M * (1 / (2 * √t)) * t = t ^ M * √t / 2 := by
      calc t ^ M * (1 / (2 * √t)) * t = t ^ M * (t / √t) / 2 := by ring
        _ = _ := by rw [div_sqrt]
    have h0 : 0 ≤ (M : ℝ) * t ^ (M - 1) * √t * t := by have := ht.1; positivity
    calc C * (t ^ M * √t) = 2 * C * (t ^ M * √t / 2) := by ring
      _ ≤ 2 * C * (M * t ^ (M - 1) * √t * t + t ^ M * √t / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [← e]; ring
  have hmono : ∀ σ : ℝ, |σ| ≤ 1 → MonotoneOn (fun t => B t + σ * E t) (Ioo 0 (1 / 2)) := by
    intro σ hσ
    have hD : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun t => B t + σ * E t) _ t := fun t ht =>
      (hdB t ht).add ((hdE t ht).const_mul σ)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht; exact (hD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hD t ht).deriv]
      have h1 := hcmp t ht
      have h2 : |σ * ((h t - S.val t) / t)| ≤ |(h t - S.val t) / t| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hσ
      linarith [neg_abs_le (σ * ((h t - S.val t) / t))]
  have hdiff : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Ioo (0 : ℝ) (1 / 2), s ≤ t →
      |E t - E s| ≤ B t := by
    intro s hs t ht hst
    have h1 := hmono 1 (by simp) hs ht hst
    have h2 := hmono (-1) (by simp) hs ht hst
    have h3 : 0 ≤ B s := by have := hs.1; positivity
    simp only at h1 h2
    rw [abs_le]; constructor <;> linarith
  -- the logarithmic polynomial of `E`
  obtain ⟨P, S', rfl⟩ : ∃ P S', S = P :: S' := by
    cases S with
    | nil => simp at hl
    | cons P S' => exact ⟨P, S', rfl⟩
  set R : Polynomial ℝ :=
    Q - (HplCertL.toPoly (c :: HplCertL.int0 0 P)).comp (-Polynomial.X) with hR
  have hRe : ∀ y, R.eval y = Q.eval y - HplCertL.val (-y) (c :: HplCertL.int0 0 P) := fun y => by
    simp [hR, HplCertL.eval_toPoly]
  have hR0 : R.eval 0 = 0 := by simp [hRe, hQ, HplCertL.val, hplCertEval]
  have hER : Tendsto (fun t => E t - R.eval (-log t)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨D, hD, hDb⟩ := hplCert_bound_S (HplCertS.intTail 0 S')
    have h1 : Tendsto (fun t : ℝ => t * (HplCertS.intTail 0 S').val t) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => D * √t) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this.const_mul D
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [norm_eq_abs, abs_mul, abs_of_pos ht.1]
      calc t * |(HplCertS.intTail 0 S').val t|
          = |(HplCertS.intTail 0 S').val t| * √t * √t := by
            rw [mul_assoc, mul_self_sqrt ht.1.le, mul_comm]
        _ ≤ D * √t := mul_le_mul_of_nonneg_right (hDb t ht) (sqrt_nonneg _)
    have h2 := hlim.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun t => ?_
    simp only [hE, hRe, HplCertS.int, HplCertS.val_cons, neg_neg]
    ring
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ => exp (-y)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero,
        Eventually.of_forall fun y => exp_pos _⟩
    have hbd : IsBoundedUnder (· ≤ ·) atTop fun y => |R.eval y| := by
      refine ⟨|E (1 / 4)| + B (1 / 4) + 1, ?_⟩
      have h1 := hexp.eventually ((hER.eventually (Metric.ball_mem_nhds 0 one_pos)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))
      rw [eventually_map]
      filter_upwards [h1] with y hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [dist_zero_right, norm_eq_abs, log_exp, neg_neg] at hy1
      have h3 := hdiff (exp (-y)) ⟨hy2.1, by linarith [hy2.2]⟩ (1 / 4) (by norm_num) hy2.2.le
      have h4 : R.eval y = E (1 / 4) - (E (1 / 4) - E (exp (-y))) -
        (E (exp (-y)) - R.eval y) := by ring
      rw [h4]
      have h5 := abs_sub (E (1 / 4) - (E (1 / 4) - E (exp (-y)))) (E (exp (-y)) - R.eval y)
      have h6 := abs_sub (E (1 / 4)) (E (1 / 4) - E (exp (-y)))
      linarith
    have hdeg := (Polynomial.isBoundedUnder_abs_atTop_iff R).1 hbd
    have hRz : ∀ y, R.eval y = 0 := fun y => by
      rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hR0 ⊢
      simpa using hR0
    simpa [hRz] using hER
  intro t ht
  have h1 : Tendsto (fun s => |E t - E s|) (𝓝[>] 0) (𝓝 |E t - 0|) :=
    (tendsto_const_nhds.sub hE0).abs
  rw [sub_zero] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact hdiff s ⟨hs.1, hs.2.trans ht.2⟩ t ht hs.2.le

end HplCertExp

end QED.Polylog.HPL
