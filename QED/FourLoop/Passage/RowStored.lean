/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.Passage.RowLegCheck
public import QED.FourLoop.Passage.RowLegHead
public import QED.FourLoop.Passage.RowLegStart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A stored row

`Stored` contains all numbers of a row for the lowest order in `d - 4`: the system, the blocks of
all legs, the points, and the bounds of the functions, of the residuals and of the joints. All of
them are integers. `Stored.row` is the row of these numbers. The theorems of this file give the
conditions of `RowData.Passed` from finite checks, one for each check, so that generated files
contain only numbers and checks:

* `Stored.deriv`, `Stored.residual`, `Stored.residual_far`: the legs;
* `Stored.joint_fin`, `Stored.joint_far`: ordinary joints;
* `Stored.joint_sing`, `Stored.end_sing`: the singular points;
* `Stored.total_le`: the sum of all errors.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Leg

open Polynomial Finset Matrix Filter Topology
open QED.FourLoop.Passage.Packed (Head Data SingTest)

noncomputable section

/-! ### The system -/

/-- The first entry of the row `i` in a column. -/
def entL (i : ℕ) (l : List (ℕ × List (List ℤ))) : List ℤ :=
  List.rec [] (fun p _ ih => bif Nat.beq p.1 i then p.2.getD 0 [] else ih) l

/-- The numbers of the rows increase, from `n` on. -/
def incr (l : List (ℕ × List (List ℤ))) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih n => and (Nat.ble n p.1) (ih (Nat.succ p.1))) l

/-- The leading coefficient of the equation of the function `i`. -/
def eqLead (S : List Col) (i : ℕ) : List ℤ := (S.getD i default).e.getD 0 []

/-- The coefficient of the function `j` in the equation of the function `i`. -/
def eqCoef (S : List Col) (i j : ℕ) : List ℤ := entL i (S.getD j default).ent

/-- The entries of all columns are in order. -/
def incrs (S : List Col) : Bool := List.rec true (fun c _ ih => and (incr c.ent 0) ih) S

theorem incrs_sound {S : List Col} (h : incrs S = true) : ∀ c ∈ S, incr c.ent 0 = true := by
  induction S with
  | nil => simp
  | cons c S ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    exact List.forall_mem_cons.2 ⟨h1, ih h2⟩

theorem incr_le {l : List (ℕ × List (List ℤ))} : ∀ {n : ℕ}, incr l n = true →
    ∀ p ∈ l, n ≤ p.1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro n h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h1 := Nat.le_of_ble_eq_true h1
    exact List.forall_mem_cons.2 ⟨h1, fun q hq => h1.trans ((Nat.le_succ _).trans (ih h2 q hq))⟩

theorem sum_entL (i : ℕ) (x : ℝ) {l : List (ℕ × List (List ℤ))} : ∀ {n : ℕ}, incr l n = true →
    (l.map fun p => if p.1 = i then evp (p.2.getD 0 []) x else 0).sum = evp (entL i l) x := by
  induction l with
  | nil => intro _ _; simp [entL, evp]
  | cons p l ih =>
    intro n h
    obtain ⟨_, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    have h3 : entL i (p :: l) = bif Nat.beq p.1 i then p.2.getD 0 [] else entL i l := rfl
    rw [List.map_cons, List.sum_cons, h3]
    by_cases hi : p.1 = i
    · have h4 : (l.map fun p => if p.1 = i then evp (p.2.getD 0 []) x else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        have h5 : p.1 + 1 ≤ q.1 := incr_le h2 q hq
        exact ite_eq_right (by omega)
      rw [h4, ite_eq_left hi, Nat.beq_eq.to_iff.2 hi, add_zero, Bool.cond_true]
    · have h4 : Nat.beq p.1 i = false := Bool.eq_false_iff.2 fun h => hi (Nat.eq_of_beq_eq_true h)
      rw [ite_eq_right hi, h4, zero_add, Bool.cond_false, ih h2]

variable {N : ℕ}

/-- The matrices of the stored system, for the lowest order. -/
def eqE (S : List Col) (s : Ord fun _ : Fin N => 0) : ℝ → ℝ := evp (eqLead S s.1)

/-- The matrices of the stored system, for the lowest order. -/
def eqM (S : List Col) (s t : Ord fun _ : Fin N => 0) : ℝ → ℝ := evp (eqCoef S s.1 t.1)

/-- **The matrix of the stored system.** -/
theorem leadMat_mul_eq {S : List Col} (h : incrs S = true) {x : ℝ}
    (he : ∀ i : Fin N, evp (eqLead S i) x ≠ 0) :
    leadMat S (fun _ : Fin N => 0) x * mat (eqE S) (eqM S) x = coeffMat S (fun _ => 0) x := by
  have h1 : mat (eqE S) (eqM S) x = blockMat (fun _ : Fin N => 0)
      (fun _ x => of fun i j => evp (eqCoef S i j) x / evp (eqLead S i) x) x := by
    ext ⟨i, a, ha⟩ ⟨j, b, hb⟩
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
    rfl
  rw [h1]
  refine leadMat_mul fun i j n hn => ?_
  obtain rfl := Nat.le_zero.1 hn
  rw [sum_range_one, of_apply]
  change evp (eqLead S i) x * _ = _
  rw [mul_div_cancel₀ _ (he i), coeff, eqCoef]
  refine (sum_entL i x (n := 0) ?_).symm
  by_cases hj : (j : ℕ) < S.length
  · exact incrs_sound h _ (getD_mem _ _ hj)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hj)]
    rfl

/-- The coefficients of the stored system. -/
theorem coeffs_eq {S : List Col} {bad : Finset ℝ}
    (h : ∀ i : Fin N, ∀ x : ℝ, 0 < x → x ∉ bad → evp (eqLead S i) x ≠ 0) :
    Coeffs (ι := Ord fun _ : Fin N => 0) (eqE S) (eqM S) bad :=
  ⟨fun _ => continuous_evp _, fun _ _ => continuous_evp _, fun s x h0 h1 => h s.1 x h0 h1⟩

/-! ### The row -/

/-- **All numbers of a row** for the lowest order in `d - 4`. -/
structure Stored where
  /-- the stored columns of the system -/
  cs : List ℕ
  /-- the legs at finite `x` -/
  legs : List (List Block)
  /-- the last leg: each block with its exponent and its first coefficient at infinity -/
  far : List ((Block × ℕ) × ℤ)
  /-- the offset with which each leg was written -/
  offs : List ℕ
  /-- the points where the legs begin, as fractions -/
  pts : List (ℕ × ℕ)
  /-- the bounds of the functions on each leg, times `2 ^ Z` -/
  bs : List (List ℕ)
  /-- the exponents in the bounds on the last leg -/
  as : List ℤ
  /-- the bounds of the residuals, times `2 ^ E` -/
  eps : List ℕ
  /-- the errors at the points, times `2 ^ E` -/
  del : List ℕ
  /-- the exponent of the unit of the errors -/
  E : ℕ
  /-- the exponent of the unit of the bounds of the functions -/
  Z : ℕ

namespace Stored

variable (D : Stored)

/-- The system. -/
def sys : List Col := cols 1 D.cs
/-- The number of the legs at finite `x`. -/
def K : ℕ := D.legs.length
/-- The leg `k`. -/
def leg (k : ℕ) : List Block := D.legs.getD k []
/-- The point `k`. -/
def pt (k : ℕ) : ℕ × ℕ := D.pts.getD k (1, 1)
/-- The point `k`. -/
def x (k : ℕ) : ℚ := (D.pt k).1 / (D.pt k).2
/-- The bound of the residual on the leg `k`. -/
def e (k : ℕ) : ℚ := D.eps.getD k 0 / 2 ^ D.E
/-- The error at the point `k`. -/
def d (k : ℕ) : ℚ := D.del.getD k 0 / 2 ^ D.E
/-- The bound of the function `i` on the leg `k`. -/
def b (k i : ℕ) : ℚ := (D.bs.getD k []).getD i 0 / 2 ^ D.Z

/-- **The row of the stored numbers.** -/
def row (N : ℕ) : RowData (Ord fun _ : Fin N => 0) where
  K := D.K
  p k := D.x k
  lam k := if k < D.K then finRow (D.leg k) D.sys (fun _ => 0)
    else farRow (D.far.map Prod.fst) D.sys fun _ => 0
  lam' k := if k < D.K then finRow' (D.leg k) D.sys (fun _ => 0)
    else farRow' (D.far.map Prod.fst) D.sys fun _ => 0
  ε k _ := D.e k
  B k s := D.b k s.1
  a s := D.as.getD s.1 0
  δ k := D.d k

variable {D} {k : ℕ}

theorem lam_fin (hk : k < D.K) : (D.row N).lam k = finRow (D.leg k) D.sys fun _ => 0 :=
  ite_eq_left hk

theorem lam_far : (D.row N).lam D.K = farRow (D.far.map Prod.fst) D.sys fun _ => 0 :=
  ite_eq_right (lt_irrefl _)

/-! ### The points -/

variable (D) in
/-- The points are positive, increase, and begin with `1`; the points `bad` are not inside a leg.
All legs were written with the offset which the tests use. -/
def ptsTest (bad : List (ℕ × ℕ)) : Bool :=
  and (and (decide (D.offs = List.replicate (D.K + 1) offset)) (decide (D.x 0 = 1)))
    (and (allBelow (fun k => decide (D.x k < D.x (k + 1))) D.K)
    (bad.all fun q => and (allBelow (fun k =>
      or (decide ((q.1 / q.2 : ℚ) ≤ D.x k)) (decide (D.x (k + 1) ≤ q.1 / q.2))) D.K)
        (decide ((q.1 / q.2 : ℚ) ≤ D.x D.K))))

/-- The set of the singular points. -/
def badSet (bad : List (ℕ × ℕ)) : Finset ℝ := by
  classical exact (bad.map fun q => (q.1 / q.2 : ℝ)).toFinset

theorem mem_badSet {bad : List (ℕ × ℕ)} {y : ℝ} :
    y ∈ badSet bad ↔ ∃ q ∈ bad, (q.1 / q.2 : ℝ) = y := by
  classical simp [badSet]

section Points

variable {bad : List (ℕ × ℕ)} (h : D.ptsTest bad = true)

include h

theorem x_zero : D.x 0 = 1 :=
  of_decide_eq_true ((Bool.and_eq_true _ _).to_iff.1 ((Bool.and_eq_true _ _).to_iff.1 h).1).2

theorem start : (D.row N).p 0 = 1 := by
  have h1 := x_zero h
  change ((D.x 0 : ℚ) : ℝ) = 1
  rw [h1, Rat.cast_one]

theorem mono_x (k : ℕ) (hk : k < D.K) : D.x k < D.x (k + 1) := of_decide_eq_true
  (allBelow_sound ((Bool.and_eq_true _ _).to_iff.1 ((Bool.and_eq_true _ _).to_iff.1 h).2).1 k hk)

theorem mono (k : ℕ) (hk : k < (D.row N).K) : (D.row N).p k < (D.row N).p (k + 1) :=
  Rat.cast_lt.2 (mono_x h k hk)

theorem one_le_x : ∀ k ≤ D.K, 1 ≤ D.x k
  | 0, _ => (x_zero h).ge
  | k + 1, hk => (one_le_x k (by omega)).trans (mono_x h k hk).le

theorem not_bad (k : ℕ) (hk : k ≤ (D.row N).K) (y : ℝ) (hy : y ∈ (D.row N).leg k) :
    y ∉ badSet bad := by
  intro h1
  obtain ⟨q, hq, rfl⟩ := mem_badSet.1 h1
  have h2 := List.all_eq_true.1 ((Bool.and_eq_true _ _).to_iff.1
    ((Bool.and_eq_true _ _).to_iff.1 h).2).2 q hq
  obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  have e1 : (q.1 / q.2 : ℝ) = ((q.1 / q.2 : ℚ) : ℝ) := by push_cast; rfl
  unfold RowData.leg at hy
  split_ifs at hy with h5
  · have h6 := allBelow_sound h3 k h5
    rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h6
    rw [e1] at hy
    rcases h6 with h6 | h6
    · exact absurd hy.1 (not_lt.2 (Rat.cast_le.2 h6))
    · exact absurd hy.2 (not_lt.2 (Rat.cast_le.2 h6))
  · obtain rfl : k = D.K := le_antisymm hk (not_lt.1 h5)
    rw [e1] at hy
    exact absurd hy (not_lt.2 (Rat.cast_le.2 (of_decide_eq_true h4)))

end Points

/-! ### The legs -/

/-- The bound of the residual of a block at finite `x`. -/
def _root_.QED.FourLoop.Passage.Leg.Block.errQ (B : Block) : ℚ :=
  (2 ^ B.P)⁻¹ * (B.L.n / (B.L.h * B.L.Q ^ B.L.D * B.L.R) *
    ((List.range B.L.es.length).map fun t =>
      ((2 * t / (B.s + 2 * B.L.κ t - (2 * B.a + 2) : ℕ)) ^ t *
        2 ^ (B.L.es.getD t (0, 0)).2 : ℚ)).sum)

theorem sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem cast_sum_map {α : Type*} (l : List α) (f : α → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem _root_.QED.FourLoop.Passage.Leg.Block.cast_errQ (B : Block) : (B.errQ : ℝ) = B.err := by
  rw [Block.errQ, Block.err, sum_range_list]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def, logBound]
  push_cast
  rfl

/-- A block at finite `x` contains the interval from `u` to `v`, and its centre is not inside if
there is a factor in front of the polynomials. -/
def place (B : Block) (u v : ℚ) : Bool :=
  and (and (decide ((B.L.C - B.L.R : ℚ) ≤ B.L.Q * u)) (decide ((B.L.Q * v : ℚ) ≤ B.L.C + B.L.R)))
    (or (and (Nat.beq B.s 0) (and (Nat.beq B.a 0) (Nat.ble B.L.es.length 1)))
      (or (decide ((B.L.C : ℚ) ≤ B.L.Q * u)) (decide ((B.L.Q * v : ℚ) ≤ B.L.C))))

variable (D) in
/-- The places of the blocks and the bound of the residual on the leg `k`. -/
def legTest (k : ℕ) : Bool :=
  and ((D.leg k).all fun B => place B (D.x k) (D.x (k + 1)))
    (decide (((D.leg k).map Block.errQ).sum ≤ D.e k))

theorem place_sound {B : Block} {u v : ℚ} (h : place B u v = true) (hR : 0 < B.L.R)
    (hQ : 0 < B.L.Q) {y : ℝ} (h1 : (u : ℝ) < y) (h2 : y < v) :
    |B.L.z y| ≤ 1 ∧ Off B.s B.a B.L.es.length (B.L.z y) := by
  simp only [place, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨h3, h4⟩, h5⟩ := h
  have hR' : (0 : ℝ) < B.L.R := by exact_mod_cast hR
  have hQ' : (0 : ℝ) < B.L.Q := by exact_mod_cast hQ
  have h3' : (B.L.C - B.L.R : ℝ) ≤ B.L.Q * u := by exact_mod_cast h3
  have h4' : (B.L.Q * v : ℝ) ≤ B.L.C + B.L.R := by exact_mod_cast h4
  have h6 := mul_lt_mul_of_pos_left h1 hQ'
  have h7 := mul_lt_mul_of_pos_left h2 hQ'
  refine ⟨?_, ?_⟩
  · rw [LegData.z, abs_le, le_div_iff₀ hR', div_le_iff₀ hR']
    constructor <;> linarith
  · rcases h5 with ⟨a1, a2, a3⟩ | h5 | h5
    · exact .inr ⟨Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2, Nat.le_of_ble_eq_true a3⟩
    · have h5' : (B.L.C : ℝ) ≤ B.L.Q * u := by exact_mod_cast h5
      exact .inl (div_ne_zero (by linarith [h5'.trans_lt h6]) hR'.ne')
    · have h5' : (B.L.Q * v : ℝ) ≤ B.L.C := by exact_mod_cast h5
      exact .inl (div_ne_zero (by linarith [h7.trans_le h5']) hR'.ne')

/-- The checks of the blocks of a leg, with the sums of the system. -/
def FinChecks (N : ℕ) (cs : List ℕ) (Bs : List Block) : Prop := ∃ m₁ m₂,
  withCols 1 cs (fun S => sumTest S m₁ m₂) = true ∧
    ∀ B ∈ Bs, withCols 1 cs (fun S => B.finCheck N [] S m₁ m₂) = true

theorem FinChecks.sound {cs : List ℕ} {Bs : List Block} (h : FinChecks N cs Bs) :
    ∀ B ∈ Bs, B.FinOk (cols 1 cs) (fun _ : Fin N => 0) ∧ B.FinPow := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h
  rw [withCols_eq] at h1
  intro B hB
  have h3 := h2 B hB
  rw [withCols_eq] at h3
  exact B.finCheck_sound h3 h1 fun _ => rfl

section Legs

variable (hk : k < D.K) (h : FinChecks N D.cs (D.leg k)) (ht : D.legTest k = true)

include hk h ht

theorem off_leg {y : ℝ} (hy : y ∈ (D.row N).leg k) : ∀ B ∈ D.leg k,
    |B.L.z y| ≤ 1 ∧ Off B.s B.a B.L.es.length (B.L.z y) := by
  intro B hB
  have h1 := (h.sound B hB).1
  have h2 := List.all_eq_true.1 ((Bool.and_eq_true _ _).to_iff.1 ht).1 B hB
  rw [RowData.leg, ite_eq_left (show k < (D.row N).K from hk)] at hy
  exact place_sound h2 h1.R_pos h1.Q_pos hy.1 hy.2

/-- **The derivative on a leg at finite `x`.** -/
theorem deriv {y : ℝ} (hy : y ∈ (D.row N).leg k) :
    HasDerivAt ((D.row N).lam k) ((D.row N).lam' k y) y := by
  have h1 : (D.row N).lam' k = finRow' (D.leg k) D.sys fun _ => 0 := ite_eq_left hk
  rw [h1, lam_fin hk]
  exact hasDerivAt_finRow fun B hB => (off_leg hk h ht hy B hB).2

/-- **The residual on a leg at finite `x`.** -/
theorem residual {X : Matrix (Ord fun _ : Fin N => 0) (Ord fun _ : Fin N => 0) ℝ} {y : ℝ}
    (hy : y ∈ (D.row N).leg k)
    (hX : leadMat D.sys (fun _ => 0) y * X = coeffMat D.sys (fun _ => 0) y) (i) :
    |((D.row N).lam' k y + (D.row N).lam k y ᵥ* X) i| ≤ (D.row N).ε k i := by
  have h1 : (D.row N).lam' k = finRow' (D.leg k) D.sys fun _ => 0 := ite_eq_left hk
  have h2 := off_leg hk h ht hy
  rw [h1, lam_fin hk]
  refine (abs_finRow_residual_le h.sound (fun B hB => (h2 B hB).1) (fun B hB => (h2 B hB).2)
    hX i).trans ?_
  have h3 : ((((D.leg k).map Block.errQ).sum : ℚ) : ℝ) ≤ D.e k :=
    Rat.cast_le.2 (of_decide_eq_true ((Bool.and_eq_true _ _).to_iff.1 ht).2)
  refine le_trans (le_of_eq ?_) h3
  rw [cast_sum_map, finErr]
  simp only [Block.cast_errQ]

end Legs

/-! ### The last leg -/

/-- The bound of the residual of a block on the last leg, for the function `j`. -/
def _root_.QED.FourLoop.Passage.Leg.Block.farErrQ (B : Block) (A j : ℕ) : ℚ :=
  (2 ^ B.P)⁻¹ * (B.L.n / (B.L.h * B.L.Q ^ B.L.D) *
    ((B.L.Q / B.L.R : ℚ) ^ (1 + ((B.L.U.get j).k.getD 0 0 : ℕ) - A : ℤ) *
      ((List.range B.L.es.length).map fun t =>
        ((2 * t / (B.s + 2 * (B.L.κ t + A) - (2 * B.a + 2) : ℕ)) ^ t *
          2 ^ (B.L.es.getD t (0, 0)).2 : ℚ)).sum))

theorem _root_.QED.FourLoop.Passage.Leg.Block.cast_farErrQ (B : Block) (A : ℕ)
    (s : Ord fun _ : Fin N => 0) : (B.farErrQ A s.1 : ℝ) = B.farErr A s := by
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  rw [Block.farErrQ, Block.farErr, sum_range_list]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def, logBound]
  push_cast
  rfl

variable (D) in
/-- The checks of the last leg: it begins behind the radius of the blocks, its residual, and the
exponents of the functions. -/
def farTests (N : ℕ) : Bool :=
  and (D.far.all fun B => and (decide ((B.1.1.L.Q : ℚ) ≤ B.1.1.L.R * D.x D.K))
      (B.1.1.expCheck B.1.2 N [] D.as))
    (allBelow (fun j => decide ((D.far.map fun B => B.1.1.farErrQ B.1.2 j).sum ≤ D.e D.K)) N)

/-- The checks of the blocks of the last leg, with the sums of the system. -/
def FarChecks (N : ℕ) (cs : List ℕ) (Bs : List ((Block × ℕ) × ℤ)) : Prop := ∃ m₁ m₂,
  withCols 1 cs (fun S => sumTest S m₁ m₂) = true ∧
    ∀ B ∈ Bs, withCols 1 cs (fun S => B.1.1.farCheck B.1.2 N [] S m₁ m₂) = true

theorem FarChecks.sound {cs : List ℕ} {Bs : List ((Block × ℕ) × ℤ)} (h : FarChecks N cs Bs) :
    ∀ B ∈ Bs, B.1.1.FarOk (cols 1 cs) (fun _ : Fin N => 0) ∧ B.1.1.FarPow B.1.2 := by
  obtain ⟨m₁, m₂, h1, h2⟩ := h
  rw [withCols_eq] at h1
  intro B hB
  have h3 := h2 B hB
  rw [withCols_eq] at h3
  exact B.1.1.farCheck_sound h3 h1 fun _ => rfl

section Far

variable (h : FarChecks N D.cs D.far) (h1 : 1 ≤ D.x D.K) (ht : D.farTests N = true)

include h h1 ht

omit ht in
/-- **The derivative on the last leg.** -/
theorem deriv_far {y : ℝ} (hy : y ∈ (D.row N).leg D.K) :
    HasDerivAt ((D.row N).lam D.K) ((D.row N).lam' D.K y) y := by
  have h2 : (D.row N).lam' D.K = farRow' (D.far.map Prod.fst) D.sys fun _ => 0 :=
    ite_eq_right (lt_irrefl _)
  rw [RowData.leg, ite_eq_right (show ¬ D.K < (D.row N).K from lt_irrefl _)] at hy
  have h3 : (1 : ℝ) ≤ D.x D.K := by exact_mod_cast h1
  rw [h2, lam_far]
  refine hasDerivAt_farRow (fun B hB => ?_) (one_pos.trans_le (h3.trans (le_of_lt hy)))
  obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
  exact (h.sound B hB').1

/-- **The residual on the last leg.** -/
theorem residual_far {X : Matrix (Ord fun _ : Fin N => 0) (Ord fun _ : Fin N => 0) ℝ} {y : ℝ}
    (hy : y ∈ (D.row N).leg D.K)
    (hX : leadMat D.sys (fun _ => 0) y * X = coeffMat D.sys (fun _ => 0) y) (i) :
    |((D.row N).lam' D.K y + (D.row N).lam D.K y ᵥ* X) i| ≤
      (D.row N).ε D.K i / y ^ (D.row N).a i / y ^ 2 := by
  have h2 : (D.row N).lam' D.K = farRow' (D.far.map Prod.fst) D.sys fun _ => 0 :=
    ite_eq_right (lt_irrefl _)
  rw [RowData.leg, ite_eq_right (show ¬ D.K < (D.row N).K from lt_irrefl _)] at hy
  have h3 : (1 : ℝ) ≤ D.x D.K := by exact_mod_cast h1
  have h4 : (1 : ℝ) ≤ y := h3.trans (le_of_lt hy)
  obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).to_iff.1 ht
  have h7 := fun B hB => (Bool.and_eq_true _ _).to_iff.1 (List.all_eq_true.1 h5 B hB)
  rw [h2, lam_far]
  refine (abs_farRow_residual_le (a := (D.row N).a) (fun B hB => ?_) (fun B hB s => ?_) h4
    (fun B hB => ?_) hX i).trans ?_
  · obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
    exact h.sound B hB'
  · obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
    exact B.1.1.expCheck_sound (h7 B hB').2 (fun _ => rfl) s
  · obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hB
    have h8 : (B.1.1.L.Q : ℝ) ≤ B.1.1.L.R * D.x D.K := by
      exact_mod_cast of_decide_eq_true (h7 B hB').1
    exact h8.trans (mul_le_mul_of_nonneg_left (le_of_lt hy) (Nat.cast_nonneg _))
  · have h8 : (((D.far.map fun B => B.1.1.farErrQ B.1.2 i.1).sum : ℚ) : ℝ) ≤ D.e D.K :=
      Rat.cast_le.2 (of_decide_eq_true (allBelow_sound h6 i.1 i.1.2))
    have h9 : farErr (D.far.map Prod.fst) i ≤ D.e D.K := by
      refine le_trans (le_of_eq ?_) h8
      rw [cast_sum_map, farErr, List.map_map]
      simp only [Block.cast_farErrQ, Function.comp_def]
    have h10 : 0 < y := one_pos.trans_le h4
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h9
      (zpow_nonneg h10.le _)) (by positivity)

end Far

/-- The decay of the functions, as fractions. -/
def decOf (l : List (ℕ × ℕ)) (j _ : ℕ) : ℕ × ℕ := at' (0, 1) l j

/-- **The start at infinity**, from the checks of the first coefficients of all blocks. -/
theorem startOk (h : FarChecks N D.cs D.far) {m₁ m₂ : ℕ}
    (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true) {l : List (ℕ × ℕ)} {j₀ m : ℕ}
    (h2 : ∀ B ∈ D.far, withCols 1 D.cs (fun S => B.1.1.startTest S m₁ (decOf l) j₀ m B.2) = true) :
    StartOk D.far D.sys (fun _ : Fin N => 0) (decOf l) j₀ m := by
  rw [withCols_eq] at h1
  refine ⟨fun B hB => (h.sound B hB).1, m₁, m₂, h1, fun B hB => ?_⟩
  have h3 := h2 B hB
  rwa [withCols_eq] at h3

/-! ### Errors at the points -/

variable (D) in
/-- The bound of the function `i` at the point `k`, on the leg to the right. -/
def bnd (k i : ℕ) : ℚ := bif Nat.blt k D.K then D.b k i else D.b k i * D.x k ^ D.as.getD i 0

variable (D) in
/-- The error `η` of the components at the point `k` gives at most the stored error. -/
def errTest (N k : ℕ) (η : ℕ → ℚ) : Bool :=
  decide (((List.range N).map fun i => η i * D.bnd k i).sum ≤ D.d k)

theorem sum_ord (f : ℕ → ℝ) : ∑ s : Ord (fun _ : Fin N => 0), f s.1 =
    ((List.range N).map f).sum := by
  rw [← sum_range_list, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => Fin.sum_univ_one fun _ => f i

theorem err_le {η : ℕ → ℚ} (h : D.errTest N k η = true) :
    (fun s : Ord fun _ : Fin N => 0 => (η s.1 : ℝ)) ⬝ᵥ (D.row N).bound k ((D.row N).p k) ≤
      (D.row N).δ k := by
  have h1 : (((List.range N).map fun i => η i * D.bnd k i).sum : ℚ) ≤ D.d k := of_decide_eq_true h
  refine le_trans (le_of_eq ?_) (Rat.cast_le (K := ℝ) |>.2 h1)
  rw [cast_sum_map, ← sum_ord fun i => ((η i * D.bnd k i : ℚ) : ℝ), dotProduct]
  refine sum_congr rfl fun s _ => ?_
  rw [Rat.cast_mul]
  congr 1
  change ((D.b k s.1 : ℚ) : ℝ) * (if k < D.K then 1 else (D.x k : ℝ) ^ D.as.getD s.1 0) = _
  rw [bnd]
  by_cases hk : k < D.K
  · rw [ite_eq_left hk, Nat.blt_eq.to_iff.2 hk, mul_one, Bool.cond_true]
  · rw [ite_eq_right hk, Bool.eq_false_iff.2 fun h' => hk (Nat.blt_eq.to_iff.1 h'), Bool.cond_false]
    push_cast; rfl

/-! ### Ordinary joints -/

section Joint

variable {e : Ord (fun _ : Fin N => 0) → ℝ → ℝ}
  {m : Ord (fun _ : Fin N => 0) → Ord (fun _ : Fin N => 0) → ℝ → ℝ} {D' P M : ℕ}
  {hs : List (ℕ × ℕ)}

variable (D) in
/-- The error at an ordinary joint from the numbers `hs` of its test, and the length of `hs`. -/
def jointTests (N k P : ℕ) (hs : List (ℕ × ℕ)) : Bool :=
  and (and (Nat.ble N D.cs.length) (allBelow (fun i => Nat.beq (hs.getD i (0, 0)).1 0) N))
    (D.errTest N k fun i => (hs.getD i (0, 0)).2 / 2 ^ P)

theorem jointTests_sound (h : D.jointTests N k P hs = true) : N ≤ D.cs.length ∧
    (∀ i : Fin N, (hs.getD i (0, 0)).1 = 0) ∧
      jointEta (o := fun _ : Fin N => 0) hs P ⬝ᵥ (D.row N).bound k ((D.row N).p k) ≤
        (D.row N).δ k := by
  simp only [jointTests, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, fun i => Nat.eq_of_beq_eq_true (allBelow_sound h2 i i.2),
    (le_of_eq ?_).trans (err_le h3)⟩
  congr 1
  funext s
  rw [jointEta]
  push_cast; rfl

theorem p_eq (k : ℕ) : (D.row N).p k = (D.pt k).1 / (D.pt k).2 := by
  change ((D.x k : ℚ) : ℝ) = _
  rw [x]; push_cast; rfl

variable (hm : ∀ k < (D.row N).K, (D.row N).p k < (D.row N).p (k + 1))

include hm

/-- **An ordinary joint** of two legs at finite `x`. -/
theorem joint_fin (hk : k + 1 < D.K) (h : jointTest 1 D.cs D' P (D.pt (k + 1)).1 (D.pt (k + 1)).2 M
      (finEnds (D.leg k) (D.leg (k + 1))) hs = true)
    (h' : D.jointTests N (k + 1) P hs = true) : (D.row N).JointOk e m k := by
  obtain ⟨h1, h2, h3⟩ := jointTests_sound h'
  exact jointOk_fin h h1 h2 (Nat.lt_of_succ_lt hk) (p_eq _) (hm (k + 1))
    (lam_fin (Nat.lt_of_succ_lt hk)) (lam_fin hk) (p_eq (N := N) (k + 1) ▸ h3)

omit hm in
/-- **The joint with the last leg.** -/
theorem joint_far (hk : k + 1 = D.K) (h : jointTest 1 D.cs D' P (D.pt (k + 1)).1 (D.pt (k + 1)).2 M
      (farEnds (D.leg k) (D.far.map Prod.fst)) hs = true)
    (h' : D.jointTests N (k + 1) P hs = true) : (D.row N).JointOk e m k := by
  obtain ⟨h1, h2, h3⟩ := jointTests_sound h'
  exact jointOk_far h h1 h2 hk (p_eq _) (lam_fin (by omega)) (hk ▸ lam_far)
    (p_eq (N := N) (k + 1) ▸ h3)

end Joint

/-! ### Singular points -/

section Singular

variable {bad : Finset ℝ} {T : Leg.Tab} {c : Data}

/-- The finite part of the table, for the function `i`. -/
def finQ (T : Leg.Tab) (n i : ℕ) : ℚ := (at' 0 (T.at 0 i 0) 0 : ℤ) / n

theorem fin_eq (s : Ord fun _ : Fin N => 0) : c.fin T s = finQ T c.n s.1 := by
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  rw [Data.fin, Packed.vec, Packed.rowQ, finQ, at'_eq, Tab.at, at'_eq, at'_eq, at'_eq]
  push_cast
  congr 1
  cases ((T.getD i []).getD 0 []).getD 0 [] with
  | nil => simp [evp]
  | cons c l => rw [evp_cons, zero_mul, add_zero]; rfl

/-- The blocks of a leg have the centre `C / Q` and the radius `R / Q`. -/
def centred (C Q R : ℕ) (Bs : List Block) : Bool :=
  and (and (Nat.blt 0 C) (Nat.blt 0 R))
    (Bs.all fun B => and (Nat.beq B.L.C C) (and (Nat.beq B.L.Q Q) (Nat.beq B.L.R R)))

theorem centred_sound {C Q R : ℕ} {Bs : List Block} (h : centred C Q R Bs = true) :
    0 < C ∧ 0 < R ∧ ∀ B ∈ Bs, B.L.C = C ∧ B.L.Q = Q ∧ B.L.R = R := by
  simp only [centred, Bool.and_eq_true] at h
  refine ⟨Nat.blt_eq.mp h.1.1, Nat.blt_eq.mp h.1.2, fun B hB => ?_⟩
  have h1 := List.all_eq_true.1 h.2 B hB
  simp only [Bool.and_eq_true] at h1
  exact ⟨Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2.1, Nat.eq_of_beq_eq_true h1.2.2⟩

variable (hS : incrs D.sys = true)
  (hc : ∀ i : Fin N, ∀ y : ℝ, 0 < y → y ∉ bad → evp (eqLead D.sys i) y ≠ 0)
  (hT : SingTest c N D.sys T) (hos : c.os = List.replicate N 0)
  {m₁ m₂ R R' : ℕ} (h1 : withCols 1 D.cs (fun S => sumTest S m₁ m₂) = true)
  (hm : ∀ k < (D.row N).K, (D.row N).p k < (D.row N).p (k + 1))

include hS hc hT hos h1 hm

/-- **A joint at a singular point.** -/
theorem joint_sing (hk : k + 1 < D.K) (hxs : c.xs = [])
    (ha : c.a = (D.pt (k + 1)).1) (hb : c.b = (D.pt (k + 1)).2)
    (hB : centred (D.pt (k + 1)).1 (D.pt (k + 1)).2 R (D.leg k) = true)
    (hB' : centred (D.pt (k + 1)).1 (D.pt (k + 1)).2 R' (D.leg (k + 1)) = true)
    (hF : FinChecks N D.cs (D.leg k)) (hF' : FinChecks N D.cs (D.leg (k + 1)))
    (hP : c.P = heads (D.leg k)) (hP' : c.P' = heads (D.leg (k + 1)))
    (ht : headTests N D.sys m₁ T c.n (D.leg k) 1 = true)
    (ht' : headTests N D.sys m₁ T c.n (D.leg (k + 1)) (1 + c.P.length) = true)
    (he : D.errTest N (k + 1) (fun i => |finQ T c.n i|) = true) :
    (D.row N).JointOk (eqE D.sys) (eqM D.sys) k := by
  obtain ⟨b1, b2, b3⟩ := centred_sound hB
  obtain ⟨_, b4, b5⟩ := centred_sound hB'
  rw [withCols_eq] at h1
  refine jointOk_of_legs hT (fun i => ?_) (coeffs_eq hc)
    (fun y h0 hy => leadMat_mul_eq hS fun i => hc i y h0 hy) h1 hxs b1 b2 b4 ha
    hb (p_eq _) hk.le (hm (k + 1))
    (fun B hB => ⟨(hF.sound B hB).1, b3 B hB⟩) (fun B hB => ⟨(hF'.sound B hB).1, b5 B hB⟩)
    hP hP' ht ht' (fun y => by rw [lam_fin (Nat.lt_of_succ_lt hk)])
    (fun y => by rw [lam_fin hk]) (fun i => ?_) (err_le he)
  · rw [hos]; simp [List.getD_eq_getElem?_getD]
  · rw [fin_eq, Rat.cast_abs]

/-- The further rows of the table are multiples of the relations `rel`. -/
def relTest (N : ℕ) (T : Leg.Tab) (r₀ : ℕ) (rel : ℕ → ℕ → ℚ) (f : List ℚ) : Bool :=
  allBelow (fun r => allBelow (fun i =>
    and (Nat.ble (T.at (r₀ + r) i 0).length 1)
      (decide (((at' 0 (T.at (r₀ + r) i 0) 0 : ℤ) : ℚ) = f.getD r 0 * rel r i))) N) f.length

omit hS hc hT hos h1 hm in
theorem extra_eq {rel : ℕ → ℕ → ℚ} {f : List ℚ}
    (h : relTest N T (1 + c.P.length + c.P'.length) rel f = true) {r : ℕ} (hr : r < f.length)
    (s : Ord fun _ : Fin N => 0) : c.extra T r s = f.getD r 0 * rel r s.1 := by
  have h2 := allBelow_sound (allBelow_sound h r hr) s.1 s.1.2
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  obtain ⟨_, h4⟩ := (Bool.and_eq_true _ _).to_iff.1 h2
  have h5 := of_decide_eq_true h4
  have h6 : (((at' 0 (T.at (1 + c.P.length + c.P'.length + r) i 0) 0 : ℤ) : ℚ) : ℝ) =
      ((f.getD r 0 * rel r i : ℚ) : ℝ) := congrArg _ h5
  push_cast at h6
  rw [← h6, Data.extra, Packed.vec, Packed.rowQ, at'_eq, Tab.at, at'_eq, at'_eq, at'_eq]
  rw [Nat.cast_one, div_one]
  change evp (((T.getD i []).getD 0 []).getD _ []) 0 = _
  cases ((T.getD i []).getD 0 []).getD (1 + c.P.length + c.P'.length + r) [] with
  | nil => simp [evp]
  | cons c l => rw [evp_cons, zero_mul, add_zero]; rfl

/-- **The first point**, a singular one. The row `t` is the target, the rows `rel` are relations
between the values of the functions there. -/
theorem end_sing (hK : 0 < D.K) {t : ℕ → ℚ} {rel : ℕ → ℕ → ℚ} {f : List ℚ}
    {t₀ : Ord (fun _ : Fin N => 0) → ℝ} {Φ : (Ord (fun _ : Fin N => 0) → ℝ) → Prop}
    (ht₀ : ∀ s, t₀ s = t s.1)
    (hΦ : ∀ y, Φ y → ∀ r < f.length, (fun s : Ord (fun _ : Fin N => 0) => (rel r s.1 : ℝ)) ⬝ᵥ y = 0)
    (hxs : c.xs.length = f.length)
    (ha : c.a = (D.pt 0).1) (hb : c.b = (D.pt 0).2)
    (hB : centred (D.pt 0).1 (D.pt 0).2 R (D.leg 0) = true)
    (hF : FinChecks N D.cs (D.leg 0)) (hP : c.P = []) (hP' : c.P' = heads (D.leg 0))
    (ht : headTests N D.sys m₁ T c.n (D.leg 0) 1 = true)
    (hr : relTest N T (1 + c.P.length + c.P'.length) rel f = true)
    (he : D.errTest N 0 (fun i => |t i - finQ T c.n i|) = true) :
    (D.row N).EndOk (eqE D.sys) (eqM D.sys) t₀ Φ := by
  obtain ⟨b1, b2, b3⟩ := centred_sound hB
  rw [withCols_eq] at h1
  refine endOk_of_legs hT (fun i => ?_) (coeffs_eq hc)
    (fun y h0 hy => leadMat_mul_eq hS fun i => hc i y h0 hy) h1 b1 b2 ha hb
    (p_eq _) (hm 0) (fun B hB => ⟨(hF.sound B hB).1, b3 B hB⟩) hP hP' ht
    (fun y => by rw [lam_fin hK]) (fun y hy r hr' => ?_) (fun i => ?_) (err_le he)
  · rw [hos]; simp [List.getD_eq_getElem?_getD]
  · have h2 := hΦ y hy r (hxs ▸ hr')
    have h3 : c.extra T r = (f.getD r 0 : ℝ) •
        fun s : Ord (fun _ : Fin N => 0) => (rel r s.1 : ℝ) :=
      funext fun s => extra_eq hr (hxs ▸ hr') s
    rw [h3, smul_dotProduct, h2, smul_zero]
  · rw [fin_eq, ht₀]
    push_cast; rfl

end Singular

/-! ### The sum of the errors -/

variable (D) in
/-- The sum of the bounds of all functions on the leg `k`. -/
def bsum (N k : ℕ) : ℚ := ((List.range N).map (D.b k)).sum

variable (D) in
/-- **The sum of all errors.** -/
def totalQ (N : ℕ) : ℚ := D.d 0 + ((List.range D.K).map fun k =>
  D.e k * D.bsum N k * (D.x (k + 1) - D.x k) + D.d (k + 1)).sum + D.e D.K * D.bsum N D.K / D.x D.K

theorem total_eq : (D.row N).total = D.totalQ N := by
  have h (k : ℕ) : (D.row N).ε k ⬝ᵥ (D.row N).B k = ((D.e k * D.bsum N k : ℚ) : ℝ) := by
    change ∑ s : Ord (fun _ : Fin N => 0), (D.e k : ℝ) * (D.b k s.1 : ℝ) = _
    rw [← mul_sum, sum_ord fun i => (D.b k i : ℝ), bsum, Rat.cast_mul, cast_sum_map]
  rw [RowData.total, totalQ, sum_range_list]
  simp only [h]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def]
  push_cast
  rfl

theorem total_le {ε : ℚ} (h : decide (D.totalQ N ≤ ε) = true) : (D.row N).total ≤ ε := by
  rw [total_eq]
  exact Rat.cast_le.2 (of_decide_eq_true h)

end Stored

end

end QED.FourLoop.Passage.Leg
