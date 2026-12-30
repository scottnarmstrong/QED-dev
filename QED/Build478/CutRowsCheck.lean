/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.DerivativeSteps
public import QED.Build478.CutRows
public import QED.FourLoop.Passage.RowTestCore
import Mathlib.Algebra.Polynomial.Div

/-! # Integer coefficient tests for sums of rational polynomials modulo powers of the variable -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset
open QED.FourLoop.Passage.Packed (Ops Rel pOps nOps zOps horn rel_eval rel_bound)
open QED.Quadrature.ComplexPanel (bindN bindZ bindN_eq bindZ_eq)
open QED.FourLoop.Passage (Col)

noncomputable section
open QED.FourLoop.Passage.Leg (ITree polL coeff_polL addL mulL smulL shiftL
  polL_addL polL_mulL polL_smulL polL_shiftL)

/-- The coefficients of a rational polynomial with a common positive denominator. -/
structure FracPoly where
  den : ℕ
  num : List ℤ
  deriving DecidableEq

instance : Inhabited FracPoly := ⟨⟨1, []⟩⟩

/-- An integer coefficient list viewed as a real polynomial. -/
noncomputable def intPoly (l : List ℤ) : ℝ[X] := (polL l).map (Int.castRingHom ℝ)

/-- The real polynomial represented by rational coefficients. -/
noncomputable def FracPoly.poly (r : FracPoly) : ℝ[X] := C ((r.den : ℝ)⁻¹) * intPoly r.num

/-- The zero polynomial with denominator one. -/
def FracPoly.zero : FracPoly := ⟨1, []⟩

/-- The first `K` coefficients of the list vanish. -/
def zeroTest (K : ℕ) (l : List ℤ) : Bool := (List.range K).all fun k => l.getD k 0 == 0

/-- Vanishing of the first coefficients is divisibility by the corresponding power of `X`. -/
theorem zeroTest_sound {K : ℕ} {l : List ℤ} (h : zeroTest K l = true) :
    X ^ K ∣ intPoly l := by
  rw [X_pow_dvd_iff]
  intro k hk
  have hz := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))
  simp only [intPoly, coeff_map, coeff_polL]
  change ((l.getD k 0 : ℤ) : ℝ) = 0
  rw [hz, Int.cast_zero]

/-- A summand consists of a rational polynomial and an integer polynomial. -/
abbrev Term := FracPoly × List ℤ

/-- Multiply by the common denominator and form an integer coefficient list. -/
def cleared (D : ℕ) (terms : List Term) : List ℤ :=
  terms.foldr (fun e acc => addL (mulL (smulL (D / e.1.den : ℕ) e.1.num) e.2) acc) []

/-- Evaluation of a coefficient list without an auxiliary degree factor. -/
def shortHorn {α : Type} (o : Ops α) : List ℤ → α :=
  List.rec (o.int 0) (fun c _ acc => o.add (o.int c) (o.mul (o.mon 1) acc))

private theorem shortHorn_eq {α : Type} (o : Ops α) (l : List ℤ) :
    shortHorn o l = horn o (o.mon 1) 1 l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change o.add (o.int c) (o.mul (o.mon 1) (shortHorn o l)) =
      o.add (o.int (c * (↑(1^l.length : ℕ) : ℤ))) (o.mul (o.mon 1) (horn o (o.mon 1) 1 l))
    rw [ih]; simp

/-- Compute a sum of scaled polynomial products using the chosen operations. -/
def clearedOps {α : Type} (o : Ops α) (D : ℕ) (terms : List Term) : α :=
  List.rec (o.int 0) (fun e _ acc => if e.1.num.isEmpty then acc else
    o.add (o.mul (o.int (D / e.1.den : ℕ))
      (o.mul (shortHorn o e.1.num) (shortHorn o e.2))) acc) terms

/-- All denominators divide `D` and the packed sum vanishes modulo the required power. -/
def sumTest (K D : ℕ) (terms : List Term) : Bool :=
  (0 < D) && terms.all (fun e => D / e.1.den * e.1.den == D) &&
    bindN (Nat.succ (clearedOps nOps D terms)) fun B =>
      bindZ (clearedOps (zOps B) D terms) fun z => z.natAbs % B^K == 0

private theorem clearedOps_rel {α β : Type} {o : Ops α} {o' : Ops β} {r : α → β → Prop}
    (h : Rel o o' r) (D : ℕ) (terms : List Term) :
    r (clearedOps o D terms) (clearedOps o' D terms) := by
  induction terms with
  | nil => exact h.int 0
  | cons e l ih =>
    change r (if e.1.num.isEmpty then _ else _) (if e.1.num.isEmpty then _ else _)
    split_ifs
    · exact ih
    · have hs (l : List ℤ) : r (shortHorn o l) (shortHorn o' l) := by
        rw [shortHorn_eq, shortHorn_eq]
        exact h.horn (h.mon 1) 1 l
      exact h.add (h.mul (h.int _) (h.mul (hs _) (hs _))) ih

private theorem horn_poly (l : List ℤ) : horn pOps (pOps.mon 1) 1 l = polL l := by
  induction l with
  | nil => simp [horn, pOps]
  | cons c l ih =>
    change C (c * (↑(1^l.length : ℕ) : ℤ)) + X^1 * horn pOps (pOps.mon 1) 1 l = _
    rw [ih]
    simp

private theorem clearedOps_poly (D : ℕ) (terms : List Term) :
    clearedOps pOps D terms = polL (cleared D terms) := by
  induction terms with
  | nil => simp [clearedOps, pOps, cleared]
  | cons e l ih =>
    change (if e.1.num.isEmpty then clearedOps pOps D l else _) =
      polL (addL (mulL (smulL (D / e.1.den : ℕ) e.1.num) e.2) (cleared D l))
    split_ifs with hz
    · have he := List.isEmpty_iff.mp hz
      simp [he, smulL, mulL, addL, ih]
    · change C ((D / e.1.den : ℕ) : ℤ) *
          (shortHorn pOps e.1.num * shortHorn pOps e.2) +
          clearedOps pOps D l = _
      rw [shortHorn_eq, shortHorn_eq, horn_poly, horn_poly, polL_addL, polL_mulL, polL_smulL, ih]
      ring

/-- A packed vanishing test gives the divisibility of the cleared polynomial. -/
private theorem packed_zero_sound {K D : ℕ} {terms : List Term}
    (h : (bindN (Nat.succ (clearedOps nOps D terms)) fun B =>
      bindZ (clearedOps (zOps B) D terms) fun z => z.natAbs % B^K == 0) = true) :
    X^K ∣ intPoly (cleared D terms) := by
  let B := Nat.succ (clearedOps nOps D terms)
  have he := clearedOps_rel (rel_eval B) D terms
  obtain ⟨Q, hQ, hcoef⟩ := clearedOps_rel rel_bound D terms
  rw [bindN_eq, bindZ_eq] at h
  have hD : (B : ℤ)^K ∣ (clearedOps pOps D terms).eval (B : ℤ) := by
    rw [he]
    have hh := Int.natCast_dvd.2 (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h))
    rwa [Nat.cast_pow] at hh
  have hb (k : ℕ) : |(clearedOps pOps D terms).coeff k| < (B : ℤ) := by
    have hh : Q.coeff k ≤ Q.eval 1 := by
      rw [eval_eq_sum, Polynomial.sum]
      by_cases hk : k ∈ Q.support
      · simpa using Finset.single_le_sum (f := fun k => Q.coeff k * 1 ^ k)
          (fun _ _ => Nat.zero_le _) hk
      · rw [notMem_support_iff.1 hk]; exact Nat.zero_le _
    exact (hcoef k).trans_lt (by exact_mod_cast hh.trans_lt (by rw [hQ]; exact Nat.lt_succ_self _))
  have hz := QED.FourLoop.Passage.Packed.coeff_eq_zero_of_dvd K _ hb hD
  rw [clearedOps_poly] at hz
  rw [X_pow_dvd_iff]
  intro k hk
  simp only [intPoly, coeff_map, hz k hk, map_zero]

/-- The sum of the real polynomial products represented by the summands. -/
noncomputable def termSum (terms : List Term) : ℝ[X] :=
  (terms.map fun e => e.1.poly * intPoly e.2).sum

private theorem intPoly_add (l m : List ℤ) : intPoly (addL l m) = intPoly l + intPoly m := by
  simp [intPoly, polL_addL]

private theorem intPoly_mul (l m : List ℤ) : intPoly (mulL l m) = intPoly l * intPoly m := by
  simp [intPoly, polL_mulL]

private theorem intPoly_smul (c : ℤ) (l : List ℤ) : intPoly (smulL c l) = C (c : ℝ) * intPoly l := by
  simp [intPoly, polL_smulL]

private theorem cleared_eq {D : ℕ} (hD : 0 < D) {terms : List Term}
    (h : terms.all (fun e => D / e.1.den * e.1.den == D) = true) :
    intPoly (cleared D terms) = C (D : ℝ) * termSum terms := by
  induction terms with
  | nil => simp [cleared, termSum, intPoly]
  | cons term tail ih =>
    obtain ⟨ht, hr⟩ := (Bool.and_eq_true _ _).mp h
    have hd := Nat.eq_of_beq_eq_true ht
    have hn : (term.1.den : ℝ) ≠ 0 := by
      intro hz
      have hz' : term.1.den = 0 := by exact_mod_cast hz
      simp [hz'] at hd
      exact hD.ne' hd.symm
    have he : ((D / term.1.den : ℕ) : ℝ) = (D : ℝ) / term.1.den := by
      apply (eq_div_iff hn).2
      exact_mod_cast hd
    change intPoly (addL (mulL (smulL (D / term.1.den : ℕ) term.1.num) term.2)
      (cleared D tail)) = _
    rw [intPoly_add, intPoly_mul, intPoly_smul, ih hr]
    change _ = C (D : ℝ) * (term.1.poly * intPoly term.2 + termSum tail)
    simp only [Int.cast_natCast, he, FracPoly.poly]
    rw [div_eq_mul_inv, C_mul, mul_add]
    ring

/-- The integer test proves the congruence of the rational polynomial sum. -/
theorem sumTest_sound {K D : ℕ} {terms : List Term} (h : sumTest K D terms = true) :
    X ^ K ∣ termSum terms := by
  simp only [sumTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hD, hd⟩, hzero⟩ := h
  obtain ⟨w, hw⟩ := packed_zero_sound hzero
  rw [cleared_eq hD hd] at hw
  refine ⟨C ((D : ℝ)⁻¹) * w, ?_⟩
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  calc
    termSum terms = C ((D : ℝ)⁻¹) * (C (D : ℝ) * termSum terms) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul]
    _ = _ := by rw [hw]; ring

/-- Multiply each coefficient by its index minus the shift. -/
def eulerShift (s : ℕ) (l : List ℤ) : List ℤ :=
  l.zipIdx |>.map fun (a, i) => ((i : ℤ) - s) * a

/-- The shifted Euler derivative of the polynomial, as a coefficient list. -/
theorem intPoly_eulerShift (s : ℕ) (l : List ℤ) :
    intPoly (eulerShift s l) = X * derivative (intPoly l) - C (s : ℝ) * intPoly l := by
  ext k
  simp only [intPoly, coeff_map, coeff_polL, coeff_sub, coeff_C_mul]
  have h : (eulerShift s l).getD k 0 = ((k : ℤ) - s) * l.getD k 0 := by
    by_cases hk : k < l.length
    · simp [eulerShift, List.getD_eq_getElem?_getD, hk]
    · have hlen : (eulerShift s l).length = l.length := by simp [eulerShift]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ k),
        List.getElem?_eq_none (by omega : (eulerShift s l).length ≤ k)]
  rw [h]
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_derivative, coeff_map, coeff_polL]; ring

/-- Multiplying a coefficient list by a power of the variable. -/
theorem intPoly_shift (n : ℕ) (l : List ℤ) : intPoly (shiftL n l) = X ^ n * intPoly l := by
  simp [intPoly, polL_shiftL]

/-- The quotient congruence for the equation of a single function. -/
def quotientTest (K d v : ℕ) (lead : List ℤ) (r q : FracPoly) : Bool :=
  sumTest (K + v) (r.den * q.den) [(q, lead), (r, shiftL (d+1) [-1])]

/-- Summands of one output coefficient of a differentiated row. -/
def rowTerms (s d sh : ℕ) (r q rnew : ℕ → FracPoly) (col : Col) (l : ℕ) : List Term :=
  [(⟨(r l).den, eulerShift s (r l).num⟩, shiftL d [1]), (rnew l, shiftL sh [-1])] ++
    col.ent.map (fun e => (q e.1, e.2.getD 0 []))

/-- Check both coefficient congruences on the indicated range of indices. -/
def stepRange (K s d sh : ℕ) (v : ℕ → ℕ) (r q rnew : ℕ → FracPoly)
    (common : ℕ → ℕ) (lookup : ℕ → Col) (a n : ℕ) : Bool :=
  (List.range' a n).all fun j =>
    (quotientTest K d (v j) ((lookup j).e.getD 0 []) (r j) (q j)) &&
      sumTest K (common j) (rowTerms s d sh r q rnew (lookup j) j)

/-- The checks on consecutive ranges combine into the check on their union. -/
theorem stepRange_append {K s d sh : ℕ} {v : ℕ → ℕ} {r q rnew : ℕ → FracPoly}
    {common : ℕ → ℕ} {lookup : ℕ → Col} {a n m : ℕ}
    (h : stepRange K s d sh v r q rnew common lookup a n = true)
    (h' : stepRange K s d sh v r q rnew common lookup (a+n) m = true) :
    stepRange K s d sh v r q rnew common lookup a (n+m) = true := by
  unfold stepRange at *
  rw [← List.range'_append_1, List.all_append, h, h']
  rfl

/-- The nonzero quotient entries and a column are merged in a single pass. -/
def sparseTerms (s d sh : ℕ) (r rnew : ℕ → FracPoly)
    (q : List (ℕ × FracPoly)) (col : Col) (l : ℕ) : List Term :=
  [(⟨(r l).den, eulerShift s (r l).num⟩, shiftL d [1]), (rnew l, shiftL sh [-1])] ++
    QED.FourLoop.GroupV.Rows.foldMatching (fun p e acc => (p, e.getD 0 []) :: acc) [] q col.ent

/-- Check that the sparse quotient has the same entries as the lookup function. -/
def sparseShapeTest (N : ℕ) (q : List (ℕ × FracPoly)) (get : ℕ → FracPoly) : Bool :=
  QED.FourLoop.GroupV.Rows.increasingTest N q 0 &&
    (List.range N).all fun j => decide (get j = (QED.FourLoop.GroupV.Rows.findEntry j q).getD
      FracPoly.zero)

/-- The coefficient tests using the ordered merge for the sparse quotient. -/
def sparseStepRange (K s d sh : ℕ) (v : ℕ → ℕ) (r q rnew : ℕ → FracPoly)
    (qs : List (ℕ × FracPoly)) (common : ℕ → ℕ) (lookup : ℕ → Col) (a n : ℕ) : Bool :=
  (List.range' a n).all fun j =>
    quotientTest K d (v j) ((lookup j).e.getD 0 []) (r j) (q j) &&
      sumTest K (common j) (sparseTerms s d sh r rnew qs (lookup j) j)

/-- The checks on consecutive sparse ranges combine. -/
theorem sparseStepRange_append {K s d sh : ℕ} {v : ℕ → ℕ} {r q rnew : ℕ → FracPoly}
    {qs : List (ℕ × FracPoly)} {common : ℕ → ℕ} {lookup : ℕ → Col} {a n m : ℕ}
    (h : sparseStepRange K s d sh v r q rnew qs common lookup a n = true)
    (h' : sparseStepRange K s d sh v r q rnew qs common lookup (a+n) m = true) :
    sparseStepRange K s d sh v r q rnew qs common lookup a (n+m) = true := by
  unfold sparseStepRange at *
  rw [← List.range'_append_1, List.all_append, h, h']
  rfl

end

end QED.FourLoop.GroupV.CutRows
