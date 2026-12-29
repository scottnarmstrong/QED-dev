/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.CommonBound
public import QED.DimReg.GaussCert.LineConv
public import QED.FourLoop.SetThree.Num.Statement
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# The limit of a label from a finite check

* `labOk`: the check of a packed label with at most one numerator, on the mass shell;
* `exists_limit`: **the limit for `d → 4` and `z → z₀`**, for each `z₀ ≤ 1`, is the integral at
  `d = 4`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

/-- The data of the check of a label: the denominator, the raise of one electron, the number of the
numerator, and the circuits for its two forms. A circuit has a weight and a list of lines with
coefficients. -/
structure Lab where
  /-- The common denominator. -/
  den : ℕ
  /-- The raise of one electron, times the denominator. -/
  up : ℕ
  /-- The number of the numerator among all variables. -/
  b : Option ℕ
  /-- The circuits for the first form. -/
  cv : List (ℕ × List (ℕ × ℤ))
  /-- The circuits for the second form. -/
  cw : List (ℕ × List (ℕ × ℤ))

/-- The lines of the packed label `κ` with a power, for the check. -/
def lines (S : Sec) (L κ den : ℕ) : List Ln :=
  ((List.range S.N).filter fun i => Nat.blt 6 (dgt κ i)).map fun i =>
    ⟨i, den * (dgt κ i - 6), !decide ((S.var i).u.getD L 0 = 0),
      decide ((S.var i).u.getD L 0 = 0) && !decide ((S.var i).a = 0)⟩

/-- The weights with the masks. -/
def masks (cs : List (ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) :=
  cs.map fun e => (e.1, maskOf (e.2.map Prod.fst))

/-- The certificate for the check of the powers. -/
def Lab.cert (e : Lab) (S : Sec) (L κ : ℕ) : Cert :=
  ⟨e.den, lines S L κ e.den, e.up, masks e.cv ++ masks e.cw⟩

/-- The circuits give the form `w` up to the external momentum, and the weights have the sum
`1/2`. -/
def circOk (S : Sec) (L den : ℕ) (w : List ℤ) (cs : List (ℕ × List (ℕ × ℤ))) : Bool :=
  Nat.beq (2 * (cs.map Prod.fst).sum) den &&
    cs.all fun e => (List.range L).all fun j =>
      decide (w.getD j 0 = (e.2.map fun a => a.2 * (S.var a.1).u.getD j 0).sum)

/-- The check of the numerator. -/
def numOk (S : Sec) (L κ : ℕ) (e : Lab) : Bool :=
  match e.b with
  | none => e.cv.isEmpty && e.cw.isEmpty &&
      (List.range S.M).all fun a => Nat.beq (dgt κ (S.N + a)) 6
  | some b => Nat.ble S.N b && Nat.blt b (S.N + S.M) &&
      ((List.range S.M).all fun a =>
        Nat.beq (dgt κ (S.N + a)) (bif Nat.beq (S.N + a) b then 5 else 6)) &&
      decide ((S.var b).a = 0) && decide ((S.var b).u.getD L 0 = 0) &&
      decide ((S.var b).v.getD L 0 = 0) && circOk S L e.den (S.var b).u e.cv &&
      circOk S L e.den (S.var b).v e.cw

/-- **The check of a label**, with the table `R` of the ranks of its family. -/
def labOk (S : Sec) (L R κ : ℕ) (e : Lab) : Bool :=
  ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) &&
  numOk S L κ e && (e.cert S L κ).ok L R

/-- The selected lines in the order used by the certificate. -/
def selected (S : Sec) (κ : ℕ) : List (Fin S.N) :=
  (List.finRange S.N).filter fun i => Nat.blt 6 (dgt κ i)

/-- Reading the selected list gives an embedding because the list has no duplicates. -/
def lineEmb (S : Sec) (κ : ℕ) : Fin (selected S κ).length ↪ Fin S.N :=
  ⟨(selected S κ).get, ((List.nodup_finRange _).filter _).injective_get⟩

/-- The image of the embedding consists exactly of lines with positive powers. -/
theorem selected_iff {S : Sec} {κ : ℕ} (i : Fin S.N) :
    (∃ j, lineEmb S κ j = i) ↔ 6 < dgt κ i := by
  change (∃ j : Fin (selected S κ).length, (selected S κ).get j = i) ↔ _
  rw [← List.mem_iff_get]
  simp [selected, Nat.blt_eq]

/-- The original certificate's list, expressed using the line embedding. -/
theorem cert_lines (S : Sec) (L κ : ℕ) (e : Lab) :
    (e.cert S L κ).ls = List.ofFn (fun j =>
      let i := lineEmb S κ j
      (⟨i, e.den * (dgt κ i - 6), !decide ((S.var i).u.getD L 0 = 0),
        decide ((S.var i).u.getD L 0 = 0) && !decide ((S.var i).a = 0)⟩ : Ln)) := by
  rw [Lab.cert, lines, range_filter_map]
  exact (List.ofFn_getElem_eq_map (selected S κ) _).symm

/-- The label check gives the digit and squared mass of each line. -/
theorem checked_line {S : Sec} {L R κ : ℕ} {e : Lab}
    (h : labOk S L R κ e = true) (i : Fin S.N) :
    6 ≤ dgt κ i ∧ (S.var i).a = (S.var i).u.getD L 0 ^ 2 := by
  simp only [labOk, Bool.and_eq_true] at h
  have ha : ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
      decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
        (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) = true := by
    tauto
  have hi := List.all_eq_true.mp ha i (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  rcases hi.2 with ⟨ha, hu⟩ | ha
  · rw [ha, hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · simpa [pow_two] using ha

/-- The masks encode membership in the underlying lists of line numbers. -/
theorem mask_bit (l : List ℕ) (i : ℕ) :
    (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons j l ih =>
    rw [maskOf, List.foldr_cons]
    change ((maskOf l ||| 2 ^ j) : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    simp only [List.mem_cons, eq_comm, or_comm]

/-- Each admitted circuit uses selected lines only and contains at least one such line. -/
theorem cert_circuit {S : Sec} {L R κ : ℕ} {e : Lab}
    (hc : (e.cert S L κ).ok L R = true) {c : ℕ × ℕ} (hm : c ∈ (e.cert S L κ).cs) :
    (∀ i, c.2.testBit i = true → ∃ j, (lineEmb S κ j : ℕ) = i) ∧
    ∃ j, c.2.testBit (lineEmb S κ j) = true := by
  let cert := e.cert S L κ
  have hall : (cert.cs.all fun a => !(Nat.beq a.2 0) &&
      Nat.beq (Nat.land a.2 (cert.mask fun _ => true)) a.2) = true := by
    simp only [Cert.ok, Bool.and_eq_true] at hc
    tauto
  have h := List.all_eq_true.mp hall c hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  have hline (i : ℕ) (hi : c.2.testBit i = true) : ∃ j, (lineEmb S κ j : ℕ) = i := by
    have hb := congrArg (fun x : ℕ => x.testBit i) h.2
    change (c.2 &&& cert.mask (fun _ => true)).testBit i = c.2.testBit i at hb
    rw [Nat.testBit_and, hi, Bool.true_and] at hb
    simpa [cert, Cert.mask, cert_lines, mask_bit, List.map_ofFn] using hb
  refine ⟨hline, ?_⟩
  have hn : ∃ i, c.2.testBit i = true := by
    by_contra! hn
    have hz := Nat.zero_of_testBit_eq_false fun i => Bool.eq_false_of_not_eq_true (hn i)
    simp [hz] at h
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hline i hi
  exact ⟨j, hj ▸ hi⟩

/-- Group the integer circuit terms by their selected line, including repeated terms. -/
theorem circuit_coeffs {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N)
    (xs : List (ℕ × ℤ)) (hs : ∀ a ∈ xs, ∃ i, (f i : ℕ) = a.1) :
    ∃ c : Fin m → ℝ, (∀ j : Fin (P.L + 1), ∑ i, c i * P.vecs k (f i) j =
      (((xs.map fun a => a.2 * ((P.sec k).var a.1).u.getD j 0).sum : ℤ) : ℝ)) ∧
      ∀ i, c i ≠ 0 → (f i : ℕ) ∈ xs.map Prod.fst := by
  classical
  induction xs with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨v, hv⟩ := hs a List.mem_cons_self
    obtain ⟨c, hc, hsupport⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    refine ⟨fun i => (if i = v then (a.2 : ℝ) else 0) + c i, fun j => ?_, fun i hi => ?_⟩
    · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hc, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul]
      have he : P.vecs k (f v) j = (((P.sec k).var a.1).u.getD j 0 : ℝ) := by
        simp only [Prob.vecs, Var.vec, hv]
      rw [he]
    · by_cases h : i = v
      · simpa only [h, hv, List.map_cons] using
          (List.mem_cons_self : a.1 ∈ a.1 :: xs.map Prod.fst)
      · exact List.mem_cons_of_mem _ (hsupport i (by simpa [h] using hi))

/-- The checked loop components determine a circuit up to its external component. -/
theorem checked_circuits {P : Prob} {k m den : ℕ} {w : List ℤ}
    {cs : List (ℕ × List (ℕ × ℤ))} (f : Fin m ↪ Fin (P.sec k).N)
    (hc : circOk (P.sec k) P.L den w cs = true)
    (hs : ∀ a ∈ masks cs, ∀ i, a.2.testBit i = true → ∃ j, (f j : ℕ) = i) :
    2 * wt (masks cs) = den ∧ ∀ a ∈ masks cs, ∃ t,
      IsCirc (P.vecs k ∘ f) f (toVec P.L w) t a.2 := by
  classical
  simp only [circOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  refine ⟨by simpa [wt, masks, List.map_map, Function.comp_def] using hc.1, ?_⟩
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hsum, hsupport⟩ := circuit_coeffs f r.2 (fun b hb =>
    hs _ ha b.1 ((mask_bit _ _).2 (List.mem_map_of_mem hb)))
  let last := Fin.last P.L
  refine ⟨toVec P.L w last - ∑ i, c i * P.vecs k (f i) last, c, fun j => ?_,
    fun i hi => (mask_bit _ _).2 (hsupport i hi)⟩
  by_cases hj : j = last
  · subst j
    simp [last]
  · have hjL : (j : ℕ) < P.L := by
      have hne : (j : ℕ) ≠ P.L := fun hh => hj (Fin.ext hh)
      have := j.isLt
      omega
    simp only [show j ≠ Fin.last P.L from hj, ite_false, add_zero, Function.comp_apply]
    rw [hsum j]
    exact congrArg (fun v : ℤ => (v : ℝ)) (hc.2 r hr j hjL)

/-- Decode the numerator index and its digits, and verify the two lists of circuits. -/
private theorem checked_num {P : Prob} {k R κ : ℕ} {e : Lab}
    (hc : (e.cert (P.sec k) P.L κ).ok P.L R = true)
    (hn : numOk (P.sec k) P.L κ e = true)
    (hb0 : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) :
    ∃ b : Option (Fin ((P.sec k).N + (P.sec k).M)),
      b.map (fun i => (i : ℕ)) = e.b ∧
      NumOk P k (lineEmb (P.sec k) κ) e.den (masks e.cv) (masks e.cw) b ∧
      (∀ i, b = some i → (P.sec k).N ≤ (i : ℕ)) ∧
      ∀ i : Fin ((P.sec k).N + (P.sec k).M), (P.sec k).N ≤ (i : ℕ) →
        dgt κ i = if b = some i then 5 else 6 := by
  cases he : e.b with
  | none =>
    simp only [numOk, he, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, Nat.beq_eq] at hn
    refine ⟨none, rfl, ?_, by simp, fun i hi => ?_⟩
    · simp [NumOk, masks, hn.1.1, hn.1.2]
    · have h := hn.2 (i - (P.sec k).N) (by have := i.isLt; omega)
      rwa [show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i from by omega] at h
  | some n =>
    simp only [numOk, he, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
      Bool.cond_eq_ite, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hn
    have hN : (P.sec k).N ≤ n := by tauto
    have hK : n < (P.sec k).N + (P.sec k).M := by tauto
    let b : Fin ((P.sec k).N + (P.sec k).M) := ⟨n, hK⟩
    have hcv : circOk (P.sec k) P.L e.den ((P.sec k).var n).u e.cv = true := by tauto
    have hcw : circOk (P.sec k) P.L e.den ((P.sec k).var n).v e.cw = true := by tauto
    have hv := checked_circuits (lineEmb (P.sec k) κ) hcv fun a ha =>
      (cert_circuit hc (List.mem_append_left _ ha)).1
    have hw := checked_circuits (lineEmb (P.sec k) κ) hcw fun a ha =>
      (cert_circuit hc (List.mem_append_right _ ha)).1
    refine ⟨some b, rfl, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have ha : ((P.sec k).var b).a = 0 := by change ((P.sec k).var n).a = 0; tauto
      have hu : ((P.sec k).var b).u.getD P.L 0 = 0 := by
        change ((P.sec k).var n).u.getD P.L 0 = 0
        tauto
      have hv' : ((P.sec k).var b).v.getD P.L 0 = 0 := by
        change ((P.sec k).var n).v.getD P.L 0 = 0
        tauto
      exact ⟨ha, hb0 b, hu, hv', hv.1, hw.1, hv.2, hw.2⟩
    · exact Option.some.inj hi ▸ (show (P.sec k).N ≤ (b : ℕ) from hN)
    · have hd : ∀ a < (P.sec k).M, dgt κ ((P.sec k).N + a) =
          (if (P.sec k).N + a = n then 5 else 6) := by
        tauto
      have h := hd (i - (P.sec k).N) (by have := i.isLt; omega)
      rw [show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i from by omega] at h
      simpa [b, Fin.ext_iff, eq_comm] using h

/-- Translate digits on and off the selected lines to the powers of an integral label. -/
theorem integral_label {P : Prob} {k R κ : ℕ} {e : Lab}
    (hl : labOk (P.sec k) P.L R κ e = true)
    {b : Option (Fin ((P.sec k).N + (P.sec k).M))}
    (hb : ∀ i, b = some i → (P.sec k).N ≤ (i : ℕ))
    (hd : ∀ i : Fin ((P.sec k).N + (P.sec k).M), (P.sec k).N ≤ (i : ℕ) →
      dgt κ i = if b = some i then 5 else 6) :
    IsLab P k (lineEmb (P.sec k) κ) (fun i => dgt κ (lineEmb (P.sec k) κ i) - 6)
      b (idx _ κ) := by
  classical
  have hpos (j : Fin (selected (P.sec k) κ).length) : 6 < dgt κ (lineEmb (P.sec k) κ j) :=
    (selected_iff _).1 ⟨j, rfl⟩
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_, fun i hline hnum => ?_⟩
  · have := hpos j
    omega
  · change (dgt κ (lineEmb (P.sec k) κ j) : ℤ) - 6 =
      ((dgt κ (lineEmb (P.sec k) κ j) - 6 : ℕ) : ℤ)
    have := hpos j
    omega
  · refine ⟨?_, fun j hj => ?_⟩
    · simp [idx, hd i (hb i hi), hi]
    · have hlt : (i : ℕ) < (P.sec k).N := (mem_range_lines (S := P.sec k)).1 ⟨j, hj⟩
      exact (not_lt_of_ge (hb i hi)) hlt
  · by_cases hi : (i : ℕ) < (P.sec k).N
    · obtain ⟨j, hj⟩ := (mem_range_lines (S := P.sec k)).2 hi
      have hp : ¬6 < dgt κ j := fun hp => by
        obtain ⟨a, ha⟩ := (selected_iff j).2 hp
        exact hline a (ha ▸ hj)
      have h := (checked_line hl j).1
      change (dgt κ i : ℤ) - 6 = 0
      have hj' : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      rw [← hj']
      omega
    · simp [idx, hd i (Nat.le_of_not_gt hi), hnum]

/-- A finite index in a list built with `ofFn` retrieves the corresponding function value. -/
theorem getD_ofFn {α : Type*} {m : ℕ} (g : Fin m → α) (i : Fin m) (d : α) :
    (List.ofFn g).getD i d = g i := by
  have hi : (i : ℕ) < (List.ofFn g).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- The line flags in the certificate identify exactly the heavy lines and electrons. -/
theorem line_flags {P : Prob} {k R κ : ℕ} {e : Lab}
    (hl : labOk (P.sec k) P.L R κ e = true) (i : Fin (selected (P.sec k) κ).length) :
    let c := e.cert (P.sec k) P.L κ
    let f := lineEmb (P.sec k) κ
    ((c.ls.map (·.hv)).getD i false = true ↔
      IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f) i) ∧
    ((c.ls.map (·.el)).getD i false = true ↔ IsElectron (P.vecs k ∘ f) i) := by
  dsimp only
  simp only [cert_lines, List.map_ofFn, getD_ofFn, IsHeavy, IsElectron, Function.comp_apply,
    Prob.vecs, Var.vec, Fin.val_last, Prob.masses_eq, mul_zero, add_zero, Bool.not_eq_true',
    decide_eq_false_iff_not, Int.cast_eq_zero]
  constructor
  · let v := (P.sec k).var (lineEmb (P.sec k) κ i)
    change (decide (v.u.getD P.L 0 = 0) && !decide (v.a = 0)) = true ↔
      v.u.getD P.L 0 = 0 ∧ 0 < (v.a : ℝ)
    have ha : v.a = v.u.getD P.L 0 ^ 2 := (checked_line hl (lineEmb (P.sec k) κ i)).2
    by_cases h : v.u.getD P.L 0 = 0
    · have hv : v.a = 0 := by rw [ha, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      simp only [h, hv, decide_true, Bool.not_true, Bool.and_false, Int.cast_zero, lt_irrefl,
        and_false, Bool.false_eq_true]
    · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, false_and]
  · simp only [ne_eq, Int.cast_eq_zero]

/-- The power check gives a basis and the convergence conditions for every circuit choice. -/
theorem checked_conv {P : Prob} {k R κ : ℕ} {e : Lab}
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hl : labOk (P.sec k) P.L R κ e = true)
    (hc : (e.cert (P.sec k) P.L κ).ok P.L R = true) :
    let c := e.cert (P.sec k) P.L κ
    let f := lineEmb (P.sec k) κ
    ∀ (g : Fin c.cs.length → Fin (selected (P.sec k) κ).length) (a : Option _),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, a = some i → IsElectron (P.vecs k ∘ f) i) →
      Conv0 P k f (c.pow _ g a) := by
  intro c f g a hg ha
  have h := bounds_of_ok P.L (P.sec k).N _ (loopPart (P.vecs k)) (P.bases k) R c f
    (IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f)) (IsElectron (P.vecs k ∘ f))
    (fun _ h => exists_base_of_mem h) hr hc
    (by
      dsimp only [c, f]
      rw [cert_lines, List.map_ofFn]
      rfl)
    (fun i => (line_flags hl i).1) (fun i => (line_flags hl i).2) g a hg ha
  exact ⟨h.1, h.2⟩

/-- Pick one selected line in each circuit to get the basis required for the limit. -/
theorem base_of_choices {P : Prob} {k m : ℕ} {c : Cert}
    {f : Fin m ↪ Fin (P.sec k).N}
    (hm : ∀ a ∈ c.cs, ∃ i, a.2.testBit (f i) = true)
    (hconv : ∀ (g : Fin c.cs.length → Fin m) (a : Option (Fin m)),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, a = some i → IsElectron (P.vecs k ∘ f) i) → Conv0 P k f (c.pow m g a)) :
    ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q := by
  have h (j : Fin c.cs.length) : ∃ i, (c.cs.getD j (0, 0)).2.testBit (f i) = true := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact hm _ (List.getElem_mem j.isLt)
  choose g hg using h
  exact (hconv g none hg (by simp)).base

/-- The rectangle given by the bound contains a product neighborhood within `z ≤ 1`. -/
theorem eventually_bounded {B : ℝ → ℝ → Prop} {δ z₀ : ℝ} (hδ : 0 < δ)
    (hb : ∀ d : ℝ, |d - 4| ≤ δ →
      ∀ z : ℝ, 0 ≤ 1 - z → 1 - z ≤ 2 - z₀ → B d z) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] z₀, B q.1 q.2 := by
  have hd : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| < δ := by
    filter_upwards [Metric.ball_mem_nhds (4 : ℝ) hδ] with d hd
    simpa only [Metric.mem_ball, Real.dist_eq] using hd
  have hz : ∀ᶠ z : ℝ in 𝓝[Set.Iic 1] z₀, z₀ - 1 < z :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self z₀ zero_lt_one))
  have h1 : ∀ᶠ z : ℝ in 𝓝[Set.Iic 1] z₀, z ≤ 1 := self_mem_nhdsWithin
  exact (hd.prod_mk (h1.and hz)).mono fun q h =>
    hb q.1 h.1.le q.2 (sub_nonneg.mpr h.2.1) (by linarith [h.2.2])

/-- The dimensions in the filter avoid all rational numbers. -/
theorem toFour_irr : ∀ᶠ d : ℝ in toFour, Irr d :=
  toFour_dims.mono fun _ hd q hq => hd.2.2 ⟨q, by exact_mod_cast hq.symm⟩

/-- A label that passes the check has a limit for `d → 4` and `z → z₀`, for each `z₀ ≤ 1`: the
integral at `d = 4`. -/
theorem exists_limit :
    ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  ∀ (k K : ℕ) (D : ℤ) (R κ : ℕ) (e : Lab), P₀.Shell k 0 D →
    (∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) →
    (∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k) → (P.sec k).N + (P.sec k).M = K →
    κ / 16 ^ K = k → rankOk (P.sec k).N (P.bases k) R = true →
    labOk (P.sec k) L R κ e = true →
    ∃ (m : ℕ) (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ)
      (b : Option (Fin ((P.sec k).N + (P.sec k).M))),
      IsLab P k f p b (idx _ κ) ∧ (b.map fun i => (i : ℕ)) = e.b ∧
      ∀ z₀ ≤ (1 : ℝ), IntegrableOn (labDens P k f p b 4 z₀) (orth (Fin m)) ∧
        Tendsto (fun q : ℝ × ℝ => P.packVal K q.1 q.2 κ) (toFour ×ˢ 𝓝[Set.Iic 1] z₀)
          (𝓝 ((∫ x in orth (Fin m), labDens P k f p b 4 z₀ x : ℝ) : ℂ))
 := by
  intro L secs P₀ P k K D R κ e hs hb0 hfine hK hk hr hl
  have hl' := hl
  simp only [labOk, Bool.and_eq_true] at hl'
  have hc := hl'.2
  have hn := hl'.1.2
  let f := lineEmb (P.sec k) κ
  let c := e.cert (P.sec k) L κ
  obtain ⟨b, hbmap, hnum, hb, hd⟩ := checked_num (P := P) hc hn hb0
  have hil := integral_label (P := P) hl hb hd
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have hm : ∀ a ∈ c.cs, ∃ i, a.2.testBit (f i) = true :=
    fun _ ha => (cert_circuit hc ha).2
  have hconv := checked_conv (P := P₀) hr hl hc
  have hbase := base_of_choices (P := P₀) hm hconv
  refine ⟨_, f, _, b, hil, hbmap, fun z₀ hz₀ => ?_⟩
  obtain ⟨δ, hδ, g, hg, hbound⟩ := exists_label_bound L secs k _ D f _ b c (masks e.cv) (masks e.cw)
    (2 - z₀) hs (fun i => hb0 ((P.sec k).lines i)) hden hil.one_le
    (fun i => by dsimp only [c]; rw [cert_lines, List.map_ofFn, getD_ofFn]; rfl)
    rfl (fun i => (checked_line hl (f i)).2) hnum hm hconv
  have hlim := tendsto_val P k _ f _ b (idx _ κ) (Set.Iic 1) z₀ g toFour hil hz₀
    (fun d z hi _ hz => hfine d z hi hz) hbase hg (eventually_bounded hδ hbound)
    inferInstance nhdsWithin_le_nhds toFour_irr
  simpa only [Prob.packVal_eq (show (P.sec k).K = K from hK) hk] using hlim

end

end QED.FourLoop.Ends

end
