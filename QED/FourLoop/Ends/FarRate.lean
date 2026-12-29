/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.ShellRate
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The rate of the limit of a label far from the mass shell

The external square is `-(1 - t)` with `t → ∞`. The circuits give the external momentum, and the
powers of the lines converge without it.

* `farPlain`, `farNum`, `farProd`: the checks without a numerator and with one;
* `far_rate`: **the limit for `d → 4` is at most a negative power of `t`**, with all derivatives.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone
open QED.DimReg.GaussForm hiding loopVec
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

/-- The family with the external momentum removed from all lines. The electrons are heavy. -/
def noExt (L : ℕ) (S : Sec) : Sec :=
  ⟨S.N, S.M, S.vars.map fun v => ⟨v.a, v.b, v.u.take L, v.v.take L⟩⟩

/-- The circuits of `cs` give the form `w` plus `a` times the external momentum. -/
def farCirc (S : Sec) (L : ℕ) (w : List ℤ) (a : ℤ) (cs : List (ℕ × List (ℕ × ℤ))) : Bool :=
  cs.all fun e => (List.range (L + 1)).all fun j =>
    decide (w.getD j 0 + (if j = L then a else 0) =
      (e.2.map fun c => c.2 * (S.var c.1).u.getD j 0).sum)

/-- The sum of the weights. -/
def wtL (cs : List (ℕ × List (ℕ × ℤ))) : ℕ := (cs.map Prod.fst).sum

/-- The powers of the lines, lowered by the circuits, converge with heavy electrons. -/
def farOk (S : Sec) (L R κ den : ℕ) (cs : List (ℕ × List (ℕ × ℤ))) : Bool :=
  (⟨den, lines (noExt L S) L κ den, 0, masks cs⟩ : Cert).ok L R

/-- The form of the lines, and no numerator except perhaps `b`. -/
def farLines (S : Sec) (L κ : ℕ) (b : Option ℕ) : Bool :=
  ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) &&
  match b with
  | none => (List.range S.M).all fun a => Nat.beq (dgt κ (S.N + a)) 6
  | some b => Nat.ble S.N b && Nat.blt b (S.N + S.M) &&
      ((List.range S.M).all fun a =>
        Nat.beq (dgt κ (S.N + a)) (bif Nat.beq (S.N + a) b then 5 else 6)) &&
      decide ((S.var b).a = 0) && decide ((S.var b).u.getD L 0 = 0) &&
      decide ((S.var b).v.getD L 0 = 0)

/-- The check without a numerator: circuits `cr` for the external momentum, of weight `q / den`. -/
def farPlain (S : Sec) (L R κ den q : ℕ) (cr : List (ℕ × List (ℕ × ℤ))) : Bool :=
  farLines S L κ none && Nat.beq (wtL cr) q && farCirc S L [] 1 cr && farOk S L R κ den cr

/-- The check with a numerator `v`, `w`. The circuits for `v` give `v` plus `a` times the external
momentum, those for `w` give `w` plus `b` times it. The circuits for the external momentum are `cr`,
and for a constant term `c1` (both forms), `c2` (the first form), `c3` (the second form). -/
def farNum (S : Sec) (L R κ den q b₀ : ℕ) (a b : ℤ)
    (cr cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))) : Bool :=
  farLines S L κ (some b₀) && Nat.beq (2 * wtL cv) den && Nat.beq (2 * wtL cw) den &&
  farCirc S L (S.var b₀).u a cv && farCirc S L (S.var b₀).v b cw &&
  farCirc S L [] 1 (cr ++ c1 ++ c2 ++ c3) &&
  (Nat.beq (wtL cr) q && farOk S L R κ den (cr ++ cv ++ cw)) &&
  (decide (a * b = 0) || Nat.beq (wtL c1) (q + den) && farOk S L R κ den c1) &&
  (decide (a = 0) || Nat.beq (2 * wtL c2) (2 * q + den) && farOk S L R κ den (c2 ++ cw)) &&
  (decide (b = 0) || Nat.beq (2 * wtL c3) (2 * q + den) && farOk S L R κ den (c3 ++ cv))

/-- The check with a numerator whose first form is `c` times the line `i` without external momentum.
The value of the line `i` at the centre is bounded by its power `r / den`, and the second form is
bounded there. The minors are at most one in absolute value. -/
def farProd (S : Sec) (L R κ den q b₀ i r : ℕ) (c a b : ℤ)
    (cr cv cw c1 : List (ℕ × List (ℕ × ℤ))) : Bool :=
  farLines S L κ (some b₀) && Nat.beq (2 * wtL cv) den && Nat.beq (2 * wtL cw) den &&
  farCirc S L (S.var b₀).u a cv && farCirc S L (S.var b₀).v b cw && farCirc S L [] 1 (cr ++ c1) &&
  Nat.beq (wtL cr) q && farOk S L R κ den (cr ++ cv ++ cw) &&
  Nat.blt i S.N && Nat.blt 6 (dgt κ i) && decide ((S.var i).u.getD L 0 = 0) &&
  ((List.range L).all fun j => decide ((S.var b₀).u.getD j 0 = c * (S.var i).u.getD j 0)) &&
  Nat.ble r den && Nat.beq (wtL c1 + r) (q + den) &&
  farOk S L R κ den (c1 ++ [(r, [(i, 1)])])

/-- The conclusion at infinity: a function that is the limit of the label is at most
`t ^ (-q / den)`, with all derivatives. -/
def Far (P : Prob) (K κ q den : ℕ) : Prop :=
  ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim P K κ F t) →
    ∀ n : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[n] F t| ≤ C * t ^ (-((q : ℝ) / den))

namespace FarLabel

/-!
The label decoding and Gaussian identities follow the corresponding lemmas in
`LabelLimit`, `LabelIntegral`, `LineCentre`, and `CommonBound`. Each successful power
certificate gives an integrable envelope after removal of the external components.
The circuit identities then give decay estimates for the original family.
-/

/-- A list of circuits, each with a weight and a list of lines with integer coefficients. -/
abbrev CircuitList := List (ℕ × List (ℕ × ℤ))

/-- Read the common line conditions from any of the three checks. -/
theorem checked_line_far {S : Sec} {L κ : ℕ} {b : Option ℕ}
    (h : farLines S L κ b = true) (i : Fin S.N) :
    6 ≤ dgt κ i ∧ (S.var i).a = (S.var i).u.getD L 0 ^ 2 := by
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  rcases hi.2 with ⟨ha, hu⟩ | ha
  · rw [ha, hu]; norm_num
  · simpa [pow_two] using ha

/-- Decode the optional numerator and its packed digits. -/
theorem checked_num_far {S : Sec} {L κ : ℕ} {b : Option ℕ}
    (h : farLines S L κ b = true) :
    ∃ B : Option (Fin (S.N + S.M)),
      B.map Fin.val = b ∧
      (∀ i, B = some i → S.N ≤ (i : ℕ) ∧ (S.var i).a = 0 ∧
        (S.var i).u.getD L 0 = 0 ∧ (S.var i).v.getD L 0 = 0) ∧
      ∀ i : Fin (S.N + S.M), S.N ≤ (i : ℕ) → dgt κ i = if B = some i then 5 else 6 := by
  have hn := (Bool.and_eq_true_iff.mp h).2
  cases b with
  | none =>
    simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at hn
    refine ⟨none, rfl, by simp, fun i hi => ?_⟩
    have hd := hn (i - S.N) (by have := i.isLt; omega)
    rwa [show S.N + ((i : ℕ) - S.N) = i from by omega] at hd
  | some n =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
      Bool.cond_eq_ite, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hn
    have hN : S.N ≤ n := by tauto
    have hK : n < S.N + S.M := by tauto
    let B : Fin (S.N + S.M) := ⟨n, hK⟩
    refine ⟨some B, rfl, ?_, fun i hi => ?_⟩
    · intro i he
      obtain rfl := Option.some.inj he
      change S.N ≤ n ∧ (S.var n).a = 0 ∧ (S.var n).u.getD L 0 = 0 ∧ (S.var n).v.getD L 0 = 0
      tauto
    · have hd : ∀ a < S.M, dgt κ (S.N + a) = (if S.N + a = n then 5 else 6) := by tauto
      have he := hd (i - S.N) (by have := i.isLt; omega)
      rw [show S.N + ((i : ℕ) - S.N) = i from by omega] at he
      simpa [B, Fin.ext_iff, eq_comm] using he

/-- Translate digits on and off the selected lines to the powers of an integral label. -/
theorem integral_label_far {P : Prob} {k κ : ℕ} {b : Option ℕ}
    (hl : farLines (P.sec k) P.L κ b = true)
    {B : Option (Fin ((P.sec k).N + (P.sec k).M))}
    (hb : ∀ i, B = some i → (P.sec k).N ≤ (i : ℕ))
    (hd : ∀ i : Fin ((P.sec k).N + (P.sec k).M), (P.sec k).N ≤ (i : ℕ) →
      dgt κ i = if B = some i then 5 else 6) :
    IsLab P k (lineEmb (P.sec k) κ) (fun i => dgt κ (lineEmb (P.sec k) κ i) - 6)
      B (idx _ κ) := by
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
      have h := (checked_line_far hl j).1
      change (dgt κ i : ℤ) - 6 = 0
      have hj' : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      rw [← hj']
      omega
    · simp [idx, hd i (Nat.le_of_not_gt hi), hnum]

/-- Remove external components while retaining the mass-shell value of the external square. -/
def stripped (P : Prob) : Prob := ⟨P.L, -1, 0, P.secs.map (noExt P.L)⟩

/-- Taking a sector commutes with removing its external components. -/
theorem stripped_sec (P : Prob) (k : ℕ) :
    (stripped P).sec k = noExt P.L (P.sec k) := by
  exact List.getD_map P.secs ⟨0, 0, []⟩ (noExt P.L)

/-- The variable lookup in the stripped sector keeps both mass coefficients. -/
theorem noExt_var (L : ℕ) (S : Sec) (i : ℕ) :
    (noExt L S).var i =
      ⟨(S.var i).a, (S.var i).b, (S.var i).u.take L, (S.var i).v.take L⟩ := by
  simpa only [noExt, Sec.var, List.take_nil] using
    (List.getD_map S.vars ⟨0, 0, [], []⟩ (n := i)
      (fun v : Var => (⟨v.a, v.b, v.u.take L, v.v.take L⟩ : Var)))

/-- Truncating a list preserves its entries strictly below the cutoff. -/
theorem getD_take_lt {l : List ℤ} {j L : ℕ} (hj : j < L) :
    (l.take L).getD j 0 = l.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

/-- At the cutoff the truncated vector has zero external component. -/
theorem getD_take_self (l : List ℤ) (L : ℕ) :
    (l.take L).getD L 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
  rfl

/-- The loop bases use entries only below the cutoff. -/
theorem stripped_bases (P : Prob) (k : ℕ) :
    (stripped P).bases k = P.bases k := by
  unfold Prob.bases
  rw [stripped_sec]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [noExt_var]
  exact getD_take_lt (List.mem_range.mp hj)

/-- The compact certificate corresponding to a far-end check. -/
def farCert (P : Prob) (k κ den : ℕ) (cs : CircuitList) : Cert :=
  ⟨den, lines (noExt P.L (P.sec k)) P.L κ den, 0, masks cs⟩

/-- The certificate uses the selected lines with their external components removed. -/
theorem cert_lines_far (P : Prob) (k κ den : ℕ) (cs : CircuitList) :
    (farCert P k κ den cs).ls = List.ofFn (fun j =>
      let i := lineEmb (P.sec k) κ j
      ⟨i, den * (dgt κ i - 6), false, !decide (((P.sec k).var i).a = 0)⟩) := by
  unfold farCert
  change lines (noExt P.L (P.sec k)) P.L κ den = _
  rw [lines, range_filter_map]
  have h (i : Fin (noExt P.L (P.sec k)).N) :
      (⟨i, den * (dgt κ i - 6), !decide (((noExt P.L (P.sec k)).var i).u.getD P.L 0 = 0),
        decide (((noExt P.L (P.sec k)).var i).u.getD P.L 0 = 0) &&
          !decide (((noExt P.L (P.sec k)).var i).a = 0)⟩ : Ln) =
        ⟨i, den * (dgt κ i - 6), false, !decide (((P.sec k).var i).a = 0)⟩ := by
    simp only [noExt_var, getD_take_self, decide_true, Bool.not_true, Bool.true_and]
  refine (List.map_congr_left (fun i _ => h i)).trans ?_
  exact (List.ofFn_getElem_eq_map (selected (P.sec k) κ) _).symm

/-- Each checked circuit contains at least one line, and every such line is selected. -/
theorem cert_circuit_far {P : Prob} {k R κ den : ℕ} {cs : CircuitList}
    (hc : farOk (P.sec k) P.L R κ den cs = true) {c : ℕ × ℕ} (hm : c ∈ masks cs) :
    (∀ i, c.2.testBit i = true → ∃ j, (lineEmb (P.sec k) κ j : ℕ) = i) ∧
    ∃ j, c.2.testBit (lineEmb (P.sec k) κ j) = true := by
  let cert := farCert P k κ den cs
  have hall : (cert.cs.all fun a => !(Nat.beq a.2 0) &&
      Nat.beq (Nat.land a.2 (cert.mask fun _ => true)) a.2) = true := by
    change cert.ok P.L R = true at hc
    simp only [Cert.ok, Bool.and_eq_true] at hc
    tauto
  have h := List.all_eq_true.mp hall c hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
  have hline (i : ℕ) (hi : c.2.testBit i = true) : ∃ j, (lineEmb (P.sec k) κ j : ℕ) = i := by
    have hb := congrArg (fun x : ℕ => x.testBit i) h.2
    change (c.2 &&& cert.mask (fun _ => true)).testBit i = c.2.testBit i at hb
    rw [Nat.testBit_and, hi, Bool.true_and] at hb
    simpa [cert, Cert.mask, cert_lines_far, mask_bit, List.map_ofFn] using hb
  refine ⟨hline, ?_⟩
  have hn : ∃ i, c.2.testBit i = true := by
    by_contra! hn
    have hz := Nat.zero_of_testBit_eq_false fun i => Bool.eq_false_of_not_eq_true (hn i)
    simp [hz] at h
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hline i hi
  exact ⟨j, hj ▸ hi⟩

/-- Every successful check has positive denominator. -/
theorem far_den {S : Sec} {L R κ den : ℕ} {cs : CircuitList}
    (h : farOk S L R κ den cs = true) : 0 < den := by
  simpa only [farOk, Cert.ok, Bool.and_eq_true, Nat.blt_eq] using
    (Bool.and_eq_true_iff.mp h).1

/-- The circuit check fixes the external offset as well as the loop components. -/
theorem checked_circuits_far {P : Prob} {k m : ℕ} {w : List ℤ} {a : ℤ}
    {cs : CircuitList} (f : Fin m ↪ Fin (P.sec k).N)
    (hc : farCirc (P.sec k) P.L w a cs = true)
    (hs : ∀ e ∈ masks cs, ∀ i, e.2.testBit i = true → ∃ j, (f j : ℕ) = i) :
    ∀ e ∈ masks cs, IsCirc (P.vecs k ∘ f) f (toVec P.L w) (-(a : ℝ)) e.2 := by
  classical
  simp only [farCirc, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  obtain ⟨c, hsum, hsupport⟩ := circuit_coeffs f r.2 (fun b hb =>
    hs _ he b.1 ((mask_bit _ _).2 (List.mem_map_of_mem hb)))
  refine ⟨c, fun j => ?_, fun i hi => (mask_bit _ _).2 (hsupport i hi)⟩
  have hj := hc r hr j j.isLt
  have h := congrArg (fun v : ℤ => (v : ℝ)) hj
  rw [Int.cast_add] at h
  rw [← hsum] at h
  change (w.getD j 0 : ℝ) + _ = _ at h
  change (w.getD j 0 : ℝ) = ∑ i, c i * P.vecs k (f i) j + _
  by_cases heq : j = Fin.last P.L
  · subst j
    simp only [Fin.val_last, ite_true] at h ⊢
    linarith
  · have hne : j.val ≠ P.L := fun hv => heq (Fin.ext hv)
    simp only [ite_eq_right hne, ite_eq_right heq, Int.cast_zero, add_zero] at h ⊢
    exact h

/-- The total weight is preserved by encoding the masks. -/
theorem wt_masks (cs : CircuitList) : wt (masks cs) = wtL cs := by
  simp [wt, wtL, masks, List.map_map, Function.comp_def]

/-- The number of the lines of the sector `k` with a positive power in the label `κ`. -/
abbrev Dim (P : Prob) (k κ : ℕ) := (selected (P.sec k) κ).length
/-- The space of the parameters of these lines. -/
abbrev X (P : Prob) (k κ : ℕ) := Fin (Dim P k κ) → ℝ
/-- The vectors of the lines with a positive power. -/
abbrev u (P : Prob) (k κ : ℕ) := P.vecs k ∘ lineEmb (P.sec k) κ
/-- The power of the line number `i` among the lines with a positive power. -/
abbrev p (P : Prob) (k κ : ℕ) (i : Fin (Dim P k κ)) :=
  dgt κ (lineEmb (P.sec k) κ i) - 6
/-- The quadratic form of these lines with the parameters `x`. -/
abbrev Q (P : Prob) (k κ : ℕ) := lineQ (u P k κ)
/-- The sum of the parameters of these lines, each times the square of its coefficient of the
external momentum. -/
abbrev M (P : Prob) (k κ : ℕ) := mass (u P k κ)
/-- The Schur complement of the loop block in the quadratic form at the parameters `x`. -/
abbrev sch (P : Prob) (k κ : ℕ) (x : X P k κ) := schur (Q P k κ x)
/-- The product, over the circuits `cs`, of the sum of the inverse parameters of the lines of the
circuit to the power given by its weight divided by `den`. -/
abbrev cir (P : Prob) (k κ den : ℕ) (cs : CircuitList) :=
  circ (lineEmb (P.sec k) κ) den (masks cs)

/-- The same selected indices, viewed in the stripped family. -/
def stripEmb (P : Prob) (k κ : ℕ) :
    Fin (Dim P k κ) ↪ Fin ((stripped P).sec k).N :=
  (lineEmb (P.sec k) κ).trans (Fin.castLEEmb (by rw [stripped_sec]; rfl))

/-- Removing the external momentum preserves the selected loop vectors. -/
theorem strip_loop (P : Prob) (k κ : ℕ) :
    loopPart ((stripped P).vecs k ∘ stripEmb P k κ) = loopPart (u P k κ) := by
  funext i j
  change Fin P.L at j
  simp only [loopPart, Function.comp_apply, Prob.vecs, Var.vec, stripped_sec, noExt_var]
  change (((((P.sec k).var (lineEmb (P.sec k) κ i)).u.take P.L).getD j 0 : ℤ) : ℝ) = _
  rw [getD_take_lt j.isLt]
  rfl

/-- All selected external entries of the stripped family vanish. -/
theorem strip_last (P : Prob) (k κ : ℕ) (i : Fin (Dim P k κ)) :
    ((stripped P).vecs k ∘ stripEmb P k κ) i (Fin.last P.L) = 0 := by
  simp only [Function.comp_apply, Prob.vecs, Var.vec, stripped_sec, noExt_var,
    Fin.val_last, getD_take_self, Int.cast_zero]

/-- The stripped Gaussian keeps the loop block and has zero Schur complement. -/
theorem strip_geometry (P : Prob) (k κ : ℕ) (x : X P k κ) :
    let Q' := lineQ ((stripped P).vecs k ∘ stripEmb P k κ) x
    loopBlock Q' = loopBlock (Q P k κ x) ∧ schur Q' = 0 := by
  let U : Fin (Dim P k κ) → Fin (P.L + 1) → ℝ := (stripped P).vecs k ∘ stripEmb P k κ
  change loopBlock (lineQ U x) = loopBlock (Q P k κ x) ∧ schur (lineQ U x) = 0
  constructor
  · apply Matrix.ext
    intro i j
    simp only [loopBlock, submatrix_apply, lineQ, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    refine sum_congr rfl fun a _ => ?_
    have h := strip_loop P k κ
    rw [show U a i.castSucc = u P k κ a i.castSucc from congrFun (congrFun h a) i,
      show U a j.castSucc = u P k κ a j.castSucc from congrFun (congrFun h a) j]
  · have hz (a : Fin (P.L + 1)) : lineQ U x a (Fin.last P.L) = 0 := by
      have hlast (i : Fin (Dim P k κ)) : U i (Fin.last P.L) = 0 := strip_last P k κ i
      simp only [lineQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        hlast, mul_zero, smul_zero, Finset.sum_const_zero]
    have hcol : (fun i : Fin P.L => lineQ U x i.castSucc (Fin.last P.L)) = 0 :=
      funext fun i => hz i.castSucc
    rw [schur, hz (Fin.last P.L), hcol, zero_dotProduct, sub_zero]

/-- The line masses are preserved when their external components are removed. -/
theorem strip_mass {P : Prob} {k κ : ℕ} {b : Option ℕ}
    (hl : farLines (P.sec k) P.L κ b = true) (x : X P k κ) :
    ∑ i, (stripped P).masses k 0 (stripEmb P k κ i) * x i = M P k κ x := by
  unfold M mass
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Prob.masses_eq, mul_zero, add_zero, stripped_sec, noExt_var, Function.comp_apply,
    Prob.vecs, Var.vec, Fin.val_last]
  change (((P.sec k).var (lineEmb (P.sec k) κ i)).a : ℝ) =
    ((((P.sec k).var (lineEmb (P.sec k) κ i)).u.getD P.L 0 : ℤ) : ℝ) ^ 2
  exact_mod_cast (checked_line_far hl (lineEmb (P.sec k) κ i)).2

/-- The power check provides convergence for all choices in the stripped family. -/
theorem strip_conv {P : Prob} {k R κ den : ℕ} {cs : CircuitList} {b : Option ℕ}
    (hl : farLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den cs = true) :
    let c := farCert P k κ den cs
    let f := stripEmb P k κ
    ∀ g (e : Option (Fin (Dim P k κ))),
      (∀ j : Fin c.cs.length, (c.cs.getD j (0, 0)).2.testBit (f (g j)) = true) →
      (∀ i, e = some i → IsElectron ((stripped P).vecs k ∘ f) i) →
      Conv0 (stripped P) k f (c.pow _ g e) := by
  intro c f g e hg he
  let P' := stripped P
  have hr' : rankOk (P'.sec k).N (P'.bases k) R = true := by
    rw [show P'.bases k = P.bases k from stripped_bases P k,
      show (P'.sec k).N = (P.sec k).N by dsimp [P']; rw [stripped_sec]; rfl]
    exact hr
  have h := bounds_of_ok P.L (P'.sec k).N _ (loopPart (P'.vecs k)) (P'.bases k) R c f
    (IsHeavy (P'.vecs k ∘ f) (P'.masses k 0 ∘ f)) (IsElectron (P'.vecs k ∘ f))
    (fun _ h => exists_base_of_mem h) hr' hc
  have hids : c.ls.map (·.i) = List.ofFn (fun i => (f i : ℕ)) := by
    dsimp only [c]
    rw [cert_lines_far, List.map_ofFn]
    rfl
  have hHv (i : Fin (Dim P k κ)) :
      (c.ls.map (·.hv)).getD i false = true ↔
        IsHeavy (P'.vecs k ∘ f) (P'.masses k 0 ∘ f) i := by
    dsimp only [c]
    rw [cert_lines_far, List.map_ofFn, getD_ofFn]
    have hnonneg : 0 ≤ ((P.sec k).var (lineEmb (P.sec k) κ i)).a := by
      rw [(checked_line_far hl (lineEmb (P.sec k) κ i)).2]
      positivity
    simp only [Function.comp_def, Bool.not_eq_true', decide_eq_false_iff_not, IsHeavy,
      show P'.vecs k (f i) (Fin.last P'.L) = 0 from strip_last P k κ i, true_and,
      Prob.masses_eq, mul_zero, add_zero, P', stripped_sec, noExt_var, Int.cast_pos]
    change ¬((P.sec k).var (lineEmb (P.sec k) κ i)).a = 0 ↔
      0 < ((P.sec k).var (lineEmb (P.sec k) κ i)).a
    omega
  have hEl (i : Fin (Dim P k κ)) :
      (c.ls.map (·.el)).getD i false = true ↔ IsElectron (P'.vecs k ∘ f) i := by
    dsimp only [c]
    rw [cert_lines_far, List.map_ofFn, getD_ofFn]
    have hlast : (P'.vecs k ∘ f) i (Fin.last P'.L) = 0 := strip_last P k κ i
    simp [IsElectron, hlast]
  exact ⟨(h hids hHv hEl g e hg he).1, (h hids hHv hEl g e hg he).2⟩

/-- The constant term of the selected lines is their external square weighted by the parameters. -/
theorem label_mass {P : Prob} {k m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (z : ℝ)
    (x : Fin m → ℝ)
    (hm : ∀ i, ((P.sec k).var (f i)).b = 0 ∧
      ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    ∑ h, ext P k f x h * ((P.sec k).form P.L z).m h =
      mass (P.vecs k ∘ f) x := by
  rw [ext, sum_extend_mul, mass]
  refine sum_congr rfl fun i _ => ?_
  have ha : (((P.sec k).var (f i)).a : ℝ) = ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
    simpa only [Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, Int.cast_pow] using
      congrArg (fun n : ℤ => (n : ℝ)) (hm i).2
  rw [Sec.form_m]
  change x i * ((((P.sec k).var (f i)).a : ℝ) + ((P.sec k).var (f i)).b * z) = _
  rw [ha, (hm i).1, Int.cast_zero, zero_mul, add_zero, mul_comm]

/-- The powers and determinant before division by the factorials. -/
def rawW (P : Prob) (k κ : ℕ) (d : ℝ) (x : X P k κ) : ℝ :=
  (∏ i, x i ^ (p P k κ i - 1)) * (loopBlock (Q P k κ x)).det ^ (-(d / 2))

/-- A successful certificate ensures a basis among the selected lines. -/
theorem selected_base {P : Prob} {k R κ den : ℕ} {cs : CircuitList} {b : Option ℕ}
    (hl : farLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den cs = true) :
    ∃ a, IsBase (loopPart (u P k κ)) a := by
  classical
  let c := farCert P k κ den cs
  have h (j : Fin c.cs.length) :
      ∃ i, (c.cs.getD j (0, 0)).2.testBit (stripEmb P k κ i) = true := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact (cert_circuit_far hc (List.getElem_mem j.isLt)).2
  choose g hg using h
  rw [← strip_loop]
  exact (strip_conv hl hr hc g none hg (by simp)).base

/-- A selected basis makes the loop block positive definite on the orthant. -/
theorem selected_geometry {P : Prob} {k κ : ℕ} {D : ℤ}
    (h : P.Shell k 0 D) (hb : ∃ a, IsBase (loopPart (u P k κ)) a)
    {x : X P k κ} (hx : x ∈ orth (Fin (Dim P k κ))) :
    (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x := by
  have hd := det_pos_zero h hb hx
  change 0 < (loopBlock (((P.sec k).form P.L 0).Q (ext P k (lineEmb (P.sec k) κ) x))).det at hd
  rw [label_form _ _ _ (fun i => h.shell.line (lineEmb (P.sec k) κ i))] at hd
  have hg := line_geometry (mem_orth.mp hx) hd
  exact ⟨hg.1, hg.2.1⟩

/-- Each successful certificate gives a common integrable bound near dimension four. -/
theorem common_circ {P : Prob} {k R κ den : ℕ} {D : ℤ}
    {b : Option ℕ} {cs : CircuitList} (hs : (stripped P).Shell k 0 D)
    (hz : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hl : farLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den cs = true)
    (hdet : ∀ x ∈ orth (Fin (Dim P k κ)), 0 ≤ (loopBlock (Q P k κ x)).det) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ h : X P k κ → ℝ, IntegrableOn h (orth (Fin (Dim P k κ))) ∧
      ∀ d, |d - 4| ≤ δ → ∀ x ∈ orth (Fin (Dim P k κ)),
        rawW P k κ d x * Real.exp (-M P k κ x) * cir P k κ den cs x ≤ h x := by
  let c := farCert P k κ den cs
  let f := stripEmb P k κ
  have hzero (i : Fin ((stripped P).sec k).N) : (((stripped P).sec k).var i).b = 0 := by
    have hv := congrArg (fun S : Sec => (S.var (i : ℕ)).b) (stripped_sec P k)
    rw [hv, noExt_var]
    exact hz ((P.sec k).lines ⟨i, by simpa only [stripped_sec, noExt] using i.isLt⟩)
  have hp (i : Fin (Dim P k κ)) : 1 ≤ p P k κ i := by
    have := (selected_iff (lineEmb (P.sec k) κ i)).mp ⟨i, rfl⟩
    change 1 ≤ dgt κ (lineEmb (P.sec k) κ i) - 6
    omega
  have hnu (i : Fin (Dim P k κ)) : (c.ls.map (·.nu)).getD i 0 = c.den * p P k κ i := by
    dsimp only [c]
    rw [cert_lines_far, List.map_ofFn, getD_ofFn]
    rfl
  have hm (a : ℕ × ℕ) (ha : a ∈ c.cs) : ∃ i, a.2.testBit (f i) = true :=
    (cert_circuit_far hc ha).2
  obtain ⟨δ, hδ, h, hi, hb⟩ :=
    exists_common_bound (stripped P) k _ D f (p P k κ) c 1 zero_lt_one hs hzero
      (far_den hc) hp hnu hm (strip_conv hl hr hc)
  refine ⟨δ, hδ, h, hi, fun d hd x hx => ?_⟩
  have he := hb d hd x hx
  obtain ⟨hloop, hsch⟩ := strip_geometry P k κ x
  change (∏ i, x i ^ (p P k κ i - 1)) *
      (loopBlock (lineQ ((stripped P).vecs k ∘ f) x)).det ^ (-(d / 2)) *
      (1 + mass ((stripped P).vecs k ∘ f) x ^ ((c.up : ℝ) / c.den)) *
      circ f c.den c.cs x * Real.exp (-(1 * ((∑ i, (stripped P).masses k 0 (f i) * x i) -
        schur (lineQ ((stripped P).vecs k ∘ f) x)))) ≤ h x at he
  rw [hloop, hsch, strip_mass hl, sub_zero, one_mul] at he
  have hcir : circ f c.den c.cs x = cir P k κ den cs x := rfl
  rw [hcir, show (c.up : ℝ) / c.den = 0 by simp [c, farCert], Real.rpow_zero] at he
  refine le_trans ?_ he
  unfold rawW
  rw [mul_right_comm _ (Real.exp _) (cir P k κ den cs x)]
  have hnonneg : 0 ≤ cir P k κ den cs x := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact Real.rpow_nonneg (invSum_nonneg _ a.2 (mem_orth.mp hx)) _
  have hW : 0 ≤ (∏ i, x i ^ (p P k κ i - 1)) *
      (loopBlock (Q P k κ x)).det ^ (-(d / 2)) :=
    mul_nonneg (prod_nonneg fun i _ => pow_nonneg (mem_orth.mp hx i).le _)
      (Real.rpow_nonneg (hdet x hx) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hW (by norm_num)) hnonneg)
    (Real.exp_pos _).le

/-- A monomial times the decaying exponential is bounded on the nonnegative half-line. -/
lemma pow_exp_bound (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n * Real.exp (-(y / 2)) ≤ 2 ^ n * (n.factorial : ℝ) := by
  have hy' : 0 ≤ y / 2 := by positivity
  have h := Real.pow_div_factorial_le_exp (y / 2) hy' n
  rw [div_le_iff₀ (by positivity), div_pow] at h
  have h' := (div_le_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    y ^ n ≤ Real.exp (y / 2) * (n.factorial : ℝ) * 2 ^ n := h'
    _ = _ := by ring

/-- A nonnegative real power times a decaying exponential is uniformly bounded. -/
theorem rpow_exp_bound {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0, y ^ a * Real.exp (-(y / 4)) ≤ C := by
  let n := ⌈a⌉₊
  have hn : a ≤ (n : ℝ) := Nat.le_ceil a
  refine ⟨1 + 4 ^ n * (n.factorial : ℝ), by positivity, fun y hy => ?_⟩
  by_cases hy1 : 1 ≤ y
  · have h := pow_exp_bound n (y := y / 2) (by positivity)
    rw [div_pow, div_eq_mul_inv, mul_assoc, mul_comm ((2 : ℝ) ^ n)⁻¹,
      ← mul_assoc, ← div_eq_mul_inv] at h
    rw [div_le_iff₀ (by positivity), show y / 2 / 2 = y / 4 by ring] at h
    have he : (2 : ℝ) ^ n * (n.factorial : ℝ) * 2 ^ n = 4 ^ n * (n.factorial : ℝ) := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    rw [he] at h
    calc
      _ ≤ y ^ n * Real.exp (-(y / 4)) := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 hn) (by positivity)
      _ ≤ _ := h.trans (le_add_of_nonneg_left zero_le_one)
  · have hpow : y ^ a ≤ 1 := Real.rpow_le_one hy (le_of_not_ge hy1) ha
    have he : Real.exp (-(y / 4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hle := mul_le_mul hpow he (Real.exp_pos _).le zero_le_one
    have hle' : y ^ a * Real.exp (-(y / 4)) ≤ 1 := by simpa only [one_mul] using hle
    exact hle'.trans (le_add_of_nonneg_right (by positivity))

/-- Combine the external circuit inequality with exponential decay without dividing by the Schur
complement. This also applies when that complement is zero. -/
private theorem damped_power {k s v C : ℝ} (_hk : 0 ≤ k) (_hs : 0 ≤ s) (hv : 0 ≤ v)
    (hev : 0 ≤ k + s - v) (hC : ∀ y ≥ 0, y ^ (k + s) * Real.exp (-(y / 4)) ≤ C)
    {t R W : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hW : 1 ≤ R ^ (k + s - v) * W) :
    t ^ s * R ^ v * Real.exp (-(t * R / 4)) ≤ t ^ (-k) * (C * W) := by
  have hRW : 0 < R ^ (k + s - v) * W := zero_lt_one.trans_le hW
  have hW₀ := pos_of_mul_pos_right hRW (Real.rpow_nonneg hR _)
  have htp : t ^ s = t ^ (-k) * t ^ (k + s) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hRp : R ^ v * R ^ (k + s - v) = R ^ (k + s) := by
    rw [← Real.rpow_add_of_nonneg hR hv hev]
    congr 1
    ring
  calc
    _ ≤ (t ^ s * R ^ v * Real.exp (-(t * R / 4))) * (R ^ (k + s - v) * W) :=
      le_mul_of_one_le_right (by positivity) hW
    _ = t ^ (-k) * ((t * R) ^ (k + s) * Real.exp (-(t * R / 4))) * W := by
      rw [htp, Real.mul_rpow ht.le hR, ← hRp]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC (t * R) (mul_nonneg ht.le hR)) hW₀.le)
        (Real.rpow_nonneg ht.le _)

/-- The integrable envelope for a nonnegative numerator amplitude near dimension four. -/
private def Rate (P : Prob) (k κ q den : ℕ) (G : ℝ → X P k κ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ h : X P k κ → ℝ, IntegrableOn h (orth (Fin (Dim P k κ))) ∧
    ∀ d, |d - 4| ≤ δ → ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ)),
      rawW P k κ d x * Real.exp (-M P k κ x) *
        (G t x * Real.exp (-(t * sch P k κ x / 4))) ≤ t ^ (-((q : ℝ) / den)) * h x

/-- A pointwise decrease of the amplitude preserves its envelope. -/
private theorem Rate.mono {P : Prob} {k κ q den : ℕ} {G H : ℝ → X P k κ → ℝ}
    (h : Rate P k κ q den H)
    (hdet : ∀ x ∈ orth (Fin (Dim P k κ)), 0 ≤ (loopBlock (Q P k κ x)).det)
    (hG : ∀ t > (8 : ℝ), ∀ x ∈ orth (Fin (Dim P k κ)), G t x ≤ H t x) :
    Rate P k κ q den G := by
  obtain ⟨δ, hδ, g, hi, h⟩ := h
  refine ⟨δ, hδ, g, hi, fun d hd t ht x hx => le_trans ?_ (h d hd t ht x hx)⟩
  have hw : 0 ≤ rawW P k κ d x := by
    unfold rawW
    exact mul_nonneg (prod_nonneg fun i _ => pow_nonneg (mem_orth.mp hx i).le _)
      (Real.rpow_nonneg (hdet x hx) _)
  gcongr
  exact hG t ht x hx

/-- A sum of amplitudes uses the sum of the two integrable envelopes. -/
private theorem Rate.add {P : Prob} {k κ q den : ℕ} {G H : ℝ → X P k κ → ℝ}
    (hG : Rate P k κ q den G) (hH : Rate P k κ q den H) :
    Rate P k κ q den (fun t x => G t x + H t x) := by
  obtain ⟨δ, hδ, g, hg, hG⟩ := hG
  obtain ⟨ε, hε, h, hh, hH⟩ := hH
  refine ⟨min δ ε, lt_min hδ hε, g + h, hg.add hh, fun d hd t ht x hx => ?_⟩
  have h₁ := hG d (hd.trans (min_le_left _ _)) t ht x hx
  have h₂ := hH d (hd.trans (min_le_right _ _)) t ht x hx
  simpa only [add_mul, mul_add, Pi.add_apply] using add_le_add h₁ h₂

/-- Nonnegative scalar multiplication preserves an integrable envelope. -/
private theorem Rate.scale {P : Prob} {k κ q den : ℕ} {G : ℝ → X P k κ → ℝ}
    (h : Rate P k κ q den G) {C : ℝ} (hC : 0 ≤ C) :
    Rate P k κ q den (fun t x => C * G t x) := by
  obtain ⟨δ, hδ, g, hg, h⟩ := h
  refine ⟨δ, hδ, fun x => C * g x, hg.const_mul C, fun d hd t ht x hx => ?_⟩
  convert mul_le_mul_of_nonneg_left (h d hd t ht x hx) hC using 1 <;> ring

/-- A vanishing amplitude has the zero envelope. -/
private theorem Rate.zero (P : Prob) (k κ q den : ℕ) : Rate P k κ q den (fun _ _ => 0) := by
  exact ⟨1, zero_lt_one, 0, integrable_zero _ _ _, by simp⟩

/-- The circuit product is nonnegative at positive parameters. -/
theorem cir_nonneg {P : Prob} {k κ den : ℕ} (cs : CircuitList)
    {x : X P k κ} (hx : x ∈ orth (Fin (Dim P k κ))) : 0 ≤ cir P k κ den cs x := by
  apply List.prod_nonneg
  intro y hy
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
  exact Real.rpow_nonneg (invSum_nonneg _ e.2 (mem_orth.mp hx)) _

/-- Concatenation of circuit lists multiplies the circuit products. -/
theorem cir_append (P : Prob) (k κ den : ℕ) (cs ds : CircuitList) (x : X P k κ) :
    cir P k κ den (cs ++ ds) x = cir P k κ den cs x * cir P k κ den ds x := by
  simp [cir, circ, masks]

/-- An external circuit list absorbs one power of the Schur complement for each unit of weight. -/
private theorem rate_term {P : Prob} {k R κ q den : ℕ} {D : ℤ} {b : Option ℕ}
    {exts cs : CircuitList} {H : X P k κ → ℝ} {s v : ℝ}
    (hshell : (stripped P).Shell k 0 D)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hl : farLines (P.sec k) P.L κ b = true)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hc : farOk (P.sec k) P.L R κ den (exts ++ cs) = true)
    (hcir : farCirc (P.sec k) P.L [] 1 exts = true)
    (hwt : (wtL exts : ℝ) / den = (q : ℝ) / den + s - v)
    (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hgeo : ∀ x ∈ orth (Fin (Dim P k κ)),
      (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x)
    (hH : ∀ x ∈ orth (Fin (Dim P k κ)), 0 ≤ H x ∧ H x ≤ cir P k κ den cs x) :
    Rate P k κ q den (fun t x => t ^ s * sch P k κ x ^ v * H x) := by
  let f := lineEmb (P.sec k) κ
  let a : ℝ := (q : ℝ) / den
  have ha : 0 ≤ a := by positivity
  have hw : 0 ≤ a + s - v := hwt ▸ (by positivity : 0 ≤ (wtL exts : ℝ) / den)
  have hExt := checked_circuits_far f hcir (fun e he =>
    (cert_circuit_far hc (by
      simpa only [masks, List.map_append] using List.mem_append_left _ he)).1)
  obtain ⟨K, hK⟩ := one_le_schur_mul_circ P.L _ _ (u P k κ) f den (masks exts)
    (far_den hc) (fun e he => by
      have hz : toVec P.L [] = 0 := by funext j; simp [toVec]
      rw [← hz]
      simpa using hExt e he)
  obtain ⟨C, hC, hpow⟩ := rpow_exp_bound (add_nonneg ha hs)
  obtain ⟨δ, hδ, g, hg, hbound⟩ := common_circ hshell hb hl hr hc
    (fun x hx => (hgeo x hx).1.det_pos.le)
  refine ⟨δ, hδ, fun x => (C * max K 0) * g x, hg.const_mul _, ?_⟩
  intro d hd t ht x hx
  obtain ⟨hp, hR⟩ := hgeo x hx
  have hW : 0 ≤ rawW P k κ d x * Real.exp (-M P k κ x) := by
    unfold rawW
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => pow_nonneg (mem_orth.mp hx i).le _)
      (Real.rpow_nonneg hp.det_pos.le _)) (Real.exp_pos _).le
  have hke := hK x (mem_orth.mp hx) hp
  rw [wt_masks, hwt] at hke
  have hke' : 1 ≤ sch P k κ x ^ (a + s - v) * (max K 0 * cir P k κ den exts x) := by
    refine hke.trans ?_
    change K * sch P k κ x ^ (a + s - v) * cir P k κ den exts x ≤ _
    rw [mul_assoc, mul_left_comm (sch P k κ x ^ _) (max K 0)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hR _) (cir_nonneg exts hx))
  have ht₀ : 0 < t := by linarith
  have hD := damped_power ha hs hv hw hpow ht₀ hR hke'
  have hE := mul_le_mul hD (hH x hx).2 (hH x hx).1
    (mul_nonneg (Real.rpow_nonneg ht₀.le _) (mul_nonneg hC
      (mul_nonneg (le_max_right _ _) (cir_nonneg exts hx))))
  have hE' := mul_le_mul_of_nonneg_left hE hW
  calc
    _ ≤ (rawW P k κ d x * Real.exp (-M P k κ x)) *
          ((t ^ (-a) * (C * (max K 0 * cir P k κ den exts x))) * cir P k κ den cs x) := by
      convert hE' using 1; ring
    _ = t ^ (-a) * ((C * max K 0) *
          (rawW P k κ d x * Real.exp (-M P k κ x) * cir P k κ den (exts ++ cs) x)) := by
      rw [cir_append]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbound d hd x hx) (by positivity)) (by positivity)

/-- The full parameter weight, including the factorials, at any real dimension. -/
def fullW (P : Prob) (k κ : ℕ) (d : ℝ) (x : X P k κ) : ℝ :=
  (∏ i, x i ^ (p P k κ i - 1) * ((p P k κ i - 1).factorial : ℝ)⁻¹) *
    (loopBlock (Q P k κ x)).det ^ (-(d / 2))

/-- The two scalar functions entering an inserted numerator. -/
def pairAt (P : Prob) (k κ b : ℕ) (x : X P k κ) : ℝ :=
  loopPair (Q P k κ x) (toVec P.L ((P.sec k).var b).u) (toVec P.L ((P.sec k).var b).v)

/-- The product of the two inserted forms evaluated at the centre. -/
def centerAt (P : Prob) (k κ b : ℕ) (x : X P k κ) : ℝ :=
  BB (u P k κ) x (toVec P.L ((P.sec k).var b).u) (toVec P.L ((P.sec k).var b).v)

/-- Constant and linear coefficients in the end parameter. -/
def coeffA (P : Prob) (k κ : ℕ) (b : Option ℕ) (d : ℝ) (x : X P k κ) : ℝ :=
  match b with
  | none => 1
  | some j => (d / 2) * pairAt P k κ j x - centerAt P k κ j x

/-- The coefficient of the linear term in the end parameter. -/
def coeffB (P : Prob) (k κ : ℕ) (b : Option ℕ) (x : X P k κ) : ℝ :=
  match b with
  | none => 0
  | some j => centerAt P k κ j x

/-- The amplitude bounds the affine kernel at all nearby dimensions. -/
def amplitude (P : Prob) (k κ : ℕ) (b : Option ℕ) (t : ℝ) (x : X P k κ) : ℝ :=
  match b with
  | none => 1
  | some j => 3 * |pairAt P k κ j x| + 2 * (t * |centerAt P k κ j x|)

/-- The absolute coefficients in the affine kernel are bounded by the chosen amplitude. -/
theorem coeff_bound (P : Prob) (k κ : ℕ) (b : Option ℕ) {d t : ℝ}
    (hd : |d - 4| ≤ 1) (ht : 8 < t) (x : X P k κ) :
    |coeffA P k κ b d x| + t * |coeffB P k κ b x| ≤ amplitude P k κ b t x := by
  cases b with
  | none => simp [coeffA, coeffB, amplitude]
  | some j =>
    simp only [coeffA, coeffB, amplitude]
    have hd' : |d / 2| ≤ 3 := by
      rcases abs_le.mp hd with ⟨h₁, h₂⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ := abs_add_le ((d / 2) * pairAt P k κ j x) (-centerAt P k κ j x)
    rw [← sub_eq_add_neg, abs_mul, abs_neg] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hd' (abs_nonneg (pairAt P k κ j x))
    have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith)
      (abs_nonneg (centerAt P k κ j x))
    linarith

/-- The integral density is the affine kernel at arbitrary real dimension. -/
theorem density_formula {P : Prob} {k κ : ℕ}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hl : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true)
    (hm : ∀ i : Fin (Dim P k κ),
      ((P.sec k).var (lineEmb (P.sec k) κ i)).b = 0 ∧
      ((P.sec k).var (lineEmb (P.sec k) κ i)).a =
        ((P.sec k).var (lineEmb (P.sec k) κ i)).u.getD P.L 0 ^ 2)
    (B : Option (Fin ((P.sec k).N + (P.sec k).M)))
    (hB : ∀ j, B = some j → ((P.sec k).var j).a = 0 ∧ ((P.sec k).var j).b = 0)
    (d t : ℝ) (x : X P k κ) :
    labDens P k (lineEmb (P.sec k) κ) (p P k κ) B d (1 - t) x =
      fullW P k κ d x *
        (coeffA P k κ (B.map Fin.val) d x + t * coeffB P k κ (B.map Fin.val) x) *
        Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x) := by
  have hQ := label_form (lineEmb (P.sec k) κ) (1 - t) x
    (fun i => hl (lineEmb (P.sec k) κ i))
  have hmass := label_mass (lineEmb (P.sec k) κ) (1 - t) x hm
  have hsq : P.sq (1 - t) = t - 1 := by rw [Prob.sq, hs₀, hs₁]; ring
  have he : -(M P k κ x - sch P k κ x) - t * sch P k κ x =
      -M P k κ x - (t - 1) * sch P k κ x := by ring
  rw [labDens, gauss, hQ, hmass, hsq, he]
  change _ = _ * _ * Real.exp (-M P k κ x - (t - 1) * sch P k κ x)
  cases B with
  | none =>
    simp only [numFac, Option.map_none, coeffA, coeffB, fullW, mul_zero, add_zero,
      one_mul, mul_one, neg_div]
    ring
  | some j =>
    obtain ⟨ha, hb⟩ := hB j rfl
    simp only [numFac, insFac, hsq, hQ, Sec.form_m, ha, hb, Int.cast_zero, zero_mul, add_zero,
      Option.map_some, coeffA, coeffB, pairAt, centerAt, BB, fullW, neg_div]
    ring

/-- The quadratic form is continuous in the line parameters. -/
theorem continuous_Q (P : Prob) (k κ : ℕ) : Continuous (Q P k κ) := by
  apply continuous_matrix
  intro i j
  simp only [Q, lineQ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- The Schur complement is measurable even across the zero determinant locus. -/
theorem measurable_sch (P : Prob) (k κ : ℕ) : Measurable (sch P k κ) := by
  have hc := continuous_Q P k κ
  have hcol (j : Fin P.L) := (hc.matrix_elem j.castSucc (Fin.last P.L)).measurable
  exact (hc.matrix_elem _ _).measurable.sub (measurable_loopPairing hc hcol hcol)

/-- The mass is a finite sum of linear functions of the parameters. -/
theorem measurable_M (P : Prob) (k κ : ℕ) : Measurable (M P k κ) := by
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

/-- The constant and linear parts of the weighted kernel are measurable. -/
theorem measurable_coeffs_far (P : Prob) (k κ : ℕ) (b : Option ℕ) :
    Measurable (fun x => fullW P k κ 4 x * coeffA P k κ b 4 x) ∧
    Measurable (fun x => fullW P k κ 4 x * coeffB P k κ b x) := by
  have hc := continuous_Q P k κ
  have hW : Measurable (fullW P k κ 4) :=
    (Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply i).pow_const _).mul measurable_const).mul
        ((hc.matrix_submatrix _ _).matrix_det.measurable.pow_const _)
  cases b with
  | none => exact ⟨hW.mul measurable_const, hW.mul measurable_const⟩
  | some j =>
    have hP : Measurable (pairAt P k κ j) :=
      measurable_loopPairing hc (fun _ => measurable_const) (fun _ => measurable_const)
    have hC (v : Fin (P.L + 1) → ℝ) : Measurable (fun x => centerVal (Q P k κ x) v) :=
      measurable_const.sub (measurable_loopPairing hc (fun _ => measurable_const)
        (fun i => (hc.matrix_elem i.castSucc (Fin.last P.L)).measurable))
    have hB : Measurable (centerAt P k κ j) := (hC _).mul (hC _)
    exact ⟨hW.mul ((measurable_const.mul hP).sub hB), hW.mul hB⟩

/-- The bare integrable envelope also bounds the kernel with half of its exponential decay. -/
theorem weighted_half {P : Prob} {k κ : ℕ} {b : Option ℕ} {d t : ℝ}
    {x : X P k κ} (hx : x ∈ orth (Fin (Dim P k κ))) (ht : 8 < t) (hd : |d - 4| ≤ 1)
    (hdet : 0 ≤ (loopBlock (Q P k κ x)).det) (hR : 0 ≤ sch P k κ x) :
    (|fullW P k κ d x * coeffA P k κ b d x| + t * |fullW P k κ d x * coeffB P k κ b x|) *
        Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x / 2) ≤
      rawW P k κ d x * Real.exp (-M P k κ x) *
        (amplitude P k κ b t x * Real.exp (-(t * sch P k κ x / 4))) := by
  have hweight := factorial_weight (p P k κ) x (mem_orth.mp hx)
  have hD := Real.rpow_nonneg hdet (-(d / 2))
  have hW₀ : 0 ≤ fullW P k κ d x := mul_nonneg hweight.1 hD
  have hW : fullW P k κ d x ≤ rawW P k κ d x :=
    mul_le_mul_of_nonneg_right hweight.2 hD
  have ht₀ : 0 ≤ t := by linarith
  have hA₀ : 0 ≤ |coeffA P k κ b d x| + t * |coeffB P k κ b x| := by positivity
  have hA := coeff_bound P k κ b hd ht x
  have hE : Real.exp (-(M P k κ x - sch P k κ x) - t * sch P k κ x / 2) ≤
      Real.exp (-M P k κ x) * Real.exp (-(t * sch P k κ x / 4)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  simp only [abs_mul, abs_of_nonneg hW₀]
  rw [show fullW P k κ d x * |coeffA P k κ b d x| +
      t * (fullW P k κ d x * |coeffB P k κ b x|) =
        fullW P k κ d x * (|coeffA P k κ b d x| + t * |coeffB P k κ b x|) by ring]
  calc
    _ ≤ (rawW P k κ d x * amplitude P k κ b t x) *
        (Real.exp (-M P k κ x) * Real.exp (-(t * sch P k κ x / 4))) :=
      mul_le_mul (mul_le_mul hW hA hA₀ (hW₀.trans hW)) hE (Real.exp_pos _).le
        (mul_nonneg (hW₀.trans hW) (hA₀.trans hA))
    _ = _ := by ring

/-- Euler derivatives of functions agreeing on an open interval agree throughout that interval. -/
theorem theta_eq {F G : ℝ → ℝ} (h : Set.EqOn F G (Set.Ioi 8)) (n : ℕ) :
    Set.EqOn (theta^[n] F) (theta^[n] G) (Set.Ioi 8) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro t ht
    have hm : ∀ᶠ r in 𝓝 t, r ∈ Set.Ioi (8 : ℝ) := Ioi_mem_nhds (show 8 < t from ht)
    have hh : theta^[n] F =ᶠ[𝓝 t] theta^[n] G := hm.mono fun _ hmem => ih hmem
    simp only [theta, hh.deriv_eq]

/-- An integrable envelope for the affine numerator implies the claimed rate for the label. -/
private theorem far_of_rate {P : Prob} {k K κ q den : ℕ} {b : Option ℕ}
    (hs₀ : P.s₀ = 0) (hs₁ : P.s₁ = -1)
    (hline : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).isLine P.L = true)
    (hb : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0)
    (hfine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k)
    (hK : (P.sec k).N + (P.sec k).M = K) (hk : κ / 16 ^ K = k)
    (hl : farLines (P.sec k) P.L κ b = true)
    (hbase : ∃ a, IsBase (loopPart (u P k κ)) a)
    (hgeo : ∀ x ∈ orth (Fin (Dim P k κ)),
      (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x)
    (hRate : Rate P k κ q den (amplitude P k κ b)) :
    Far P K κ q den := by
  obtain ⟨B, hbmap, hB, hdigit⟩ := checked_num_far hl
  have hlabel := integral_label_far hl (fun i hi => (hB i hi).1) hdigit
  obtain ⟨δ, hδ, g, hg, hRate⟩ := hRate
  let μ := volume.restrict (orth (Fin (Dim P k κ)))
  let A := fun x => fullW P k κ 4 x * coeffA P k κ b 4 x
  let B' := fun x => fullW P k κ 4 x * coeffB P k κ b x
  let S := fun x => M P k κ x - sch P k κ x
  let R := sch P k κ
  let c : ℝ := -((q : ℝ) / den)
  have he (d : ℝ) (hd : |d - 4| ≤ min δ 1) (t : ℝ) (ht : 8 < t)
      (x : X P k κ) (hx : x ∈ orth (Fin (Dim P k κ))) :=
    (weighted_half (b := b) hx ht (hd.trans (min_le_right _ _))
      (hgeo x hx).1.det_pos.le (hgeo x hx).2).trans
        (hRate d (hd.trans (min_le_left _ _)) t ht x hx)
  have hMeas := measurable_coeffs_far P k κ b
  have hLap := lap_bound _ _ μ A B' S R g (Set.Ioi 8) c hMeas.1 hMeas.2
    ((measurable_M P k κ).sub (measurable_sch P k κ)) (measurable_sch P k κ)
    isOpen_Ioi (fun t ht => lt_trans (by norm_num : (0 : ℝ) < 8) (show 8 < t from ht))
    ((ae_restrict_mem measurableSet_orth).mono fun x hx => (hgeo x hx).2) hg
    (fun t ht => (ae_restrict_mem measurableSet_orth).mono fun x hx =>
      he 4 (by rw [sub_self, abs_zero]; exact (lt_min hδ zero_lt_one).le) t ht x hx)
  have hform (d t : ℝ) (x : X P k κ) :=
    density_formula hs₀ hs₁ hline
      (fun i => ⟨hb ((P.sec k).lines _), (checked_line_far hl (lineEmb (P.sec k) κ i)).2⟩)
      B (fun j hj => ⟨(hB j hj).2.1, hb j⟩) d t x
  simp only [hbmap] at hform
  intro F hF
  have hEq : Set.EqOn F (lap μ A B' S R) (Set.Ioi 8) := by
    intro t ht
    change 8 < t at ht
    have ht₀ : 0 < t := by linarith
    have hz : 1 - t ∈ Set.Iic (1 : ℝ) := by simp; linarith
    have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot := nhdsWithin_neBot_of_mem hz
    have hdne : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| ≤ min δ 1 := by
      filter_upwards [Metric.ball_mem_nhds (4 : ℝ) (lt_min hδ zero_lt_one)] with d hd
      exact (show |d - 4| < min δ 1 from hd).le
    have hzne' : ∀ᶠ z in 𝓝[Set.Iic (1 : ℝ)] (1 - t), z ∈ Set.Iio (1 - 8 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 1 - t < 1 - 8 by linarith))
    have hzne : ∀ᶠ z in 𝓝[Set.Iic (1 : ℝ)] (1 - t), 8 < 1 - z :=
      hzne'.mono fun z hz => by change z < 1 - 8 at hz; linarith
    have hdom : ∀ᶠ y : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
        ∀ x ∈ orth (Fin (Dim P k κ)),
          |labDens P k (lineEmb (P.sec k) κ) (p P k κ) B y.1 y.2 x| ≤ |g x| := by
      filter_upwards [hdne.prod_mk hzne] with y hy x hx
      let r := 1 - y.2
      have hr : 8 < r := hy.2
      have hr₀ : 0 ≤ r := by linarith
      have hE : Real.exp (-(M P k κ x - sch P k κ x) - r * sch P k κ x) ≤
          Real.exp (-(M P k κ x - sch P k κ x) - r * sch P k κ x / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [(hgeo x hx).2])
      have hnum := abs_add_le (fullW P k κ y.1 x * coeffA P k κ b y.1 x)
        (r * (fullW P k κ y.1 x * coeffB P k κ b x))
      rw [abs_mul r, abs_of_nonneg hr₀] at hnum
      have hdens := hform y.1 r x
      rw [show 1 - r = y.2 by dsimp [r]; ring] at hdens
      rw [hdens, abs_mul, abs_of_pos (Real.exp_pos _), mul_add,
        show fullW P k κ y.1 x * (r * coeffB P k κ b x) =
          r * (fullW P k κ y.1 x * coeffB P k κ b x) by ring]
      calc
        _ ≤ r ^ c * g x := (mul_le_mul hnum hE (Real.exp_pos _).le (by positivity)).trans
          (he y.1 hy.1 r hr x hx)
        _ ≤ r ^ c * |g x| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    have hLim := (tendsto_val P k _ _ _ B (idx _ κ) (Set.Iic 1) (1 - t)
      (fun x => |g x|) toFour hlabel hz (fun d z hi _ hz => hfine d z hi hz)
      hbase hg.abs hdom inferInstance nhdsWithin_le_nhds toFour_irr).2
    have hlap_eq : (∫ x in orth (Fin (Dim P k κ)),
        labDens P k (lineEmb (P.sec k) κ) (p P k κ) B 4 (1 - t) x) = lap μ A B' S R t := by
      unfold lap
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by rw [hform]; dsimp [A, B', S, R]; ring
    rw [hlap_eq] at hLim
    have hF' := hF t ht₀
    simp only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from hK) hk] at hF'
    exact Complex.ofReal_injective (tendsto_nhds_unique hF' hLim)
  intro n
  obtain ⟨C, hC⟩ := hLap.2 n
  exact ⟨C, fun t ht => (theta_eq hEq n ht).symm ▸ hC t ht⟩

/-- The assumptions shared by all three checks. -/
structure Context (P : Prob) (k K R κ : ℕ) (D : ℤ) : Prop where
  shell : (⟨P.L, -1, 0, P.secs⟩ : Prob).Shell k 0 D
  stripShell : (stripped P).Shell k 0 D
  s₀ : P.s₀ = 0
  s₁ : P.s₁ = -1
  constants : ∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0
  fine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k
  packedSize : (P.sec k).N + (P.sec k).M = K
  packedSector : κ / 16 ^ K = k
  rank : rankOk (P.sec k).N (P.bases k) R = true

/-- A successful certificate determines positive Gaussian geometry on the orthant. -/
theorem Context.geometry {P : Prob} {k K R κ den : ℕ} {D : ℤ}
    (h : Context P k K R κ D) {b : Option ℕ} {cs : CircuitList}
    (hl : farLines (P.sec k) P.L κ b = true)
    (hc : farOk (P.sec k) P.L R κ den cs = true) :
    ∀ x ∈ orth (Fin (Dim P k κ)), (loopBlock (Q P k κ x)).PosDef ∧ 0 ≤ sch P k κ x :=
  fun _ hx => selected_geometry h.shell (selected_base hl h.rank hc) hx

/-- A bound from any of the three checks implies the final derivative estimates. -/
private theorem Context.conclude {P : Prob} {k K R κ den q : ℕ} {D : ℤ}
    (h : Context P k K R κ D) {b : Option ℕ} {cs : CircuitList}
    (hl : farLines (P.sec k) P.L κ b = true) (hc : farOk (P.sec k) P.L R κ den cs = true)
    (hRate : Rate P k κ q den (amplitude P k κ b)) : Far P K κ q den :=
  far_of_rate h.s₀ h.s₁ h.shell.shell.line h.constants h.fine h.packedSize h.packedSector hl
    (selected_base hl h.rank hc) (h.geometry hl hc) hRate

/-- The rate of one term whose additional power factors are circuit products. -/
private theorem Context.term {P : Prob} {k K R κ q den : ℕ} {D : ℤ} (h : Context P k K R κ D)
    {b : Option ℕ} {exts cs : CircuitList} {s v : ℝ}
    (hl : farLines (P.sec k) P.L κ b = true)
    (hc : farOk (P.sec k) P.L R κ den (exts ++ cs) = true)
    (hcir : farCirc (P.sec k) P.L [] 1 exts = true)
    (hwt : (wtL exts : ℝ) / den = (q : ℝ) / den + s - v)
    (hs : 0 ≤ s) (hv : 0 ≤ v) :
    Rate P k κ q den (fun t x => t ^ s * sch P k κ x ^ v * cir P k κ den cs x) :=
  rate_term h.stripShell h.constants hl h.rank hc hcir hwt hs hv
    (h.geometry hl hc) (fun _ hx => ⟨cir_nonneg _ hx, le_rfl⟩)

/-- The first branch uses one external circuit product and no numerator. -/
private theorem plain {P : Prob} {k K R κ den q : ℕ} {D : ℤ}
    (h : Context P k K R κ D) (cr : CircuitList)
    (hc : farPlain (P.sec k) P.L R κ den q cr = true) : Far P K κ q den := by
  simp only [farPlain, Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨⟨hl, hwt⟩, hcir⟩, hok⟩ := hc
  apply h.conclude hl hok
  have hRate := h.term (q := q) (exts := cr) (cs := []) (s := 0) (v := 0) hl
    (by rwa [List.append_nil]) hcir (by simp [hwt]) le_rfl le_rfl
  change Rate P k κ q den (fun _ _ => 1)
  simpa [cir, circ, masks] using hRate

/-- Circuit decoding is valid for any sublist of a successful certificate. -/
theorem circuits_of_sublist {P : Prob} {k R κ den : ℕ} {cs ds : CircuitList}
    {w : List ℤ} {a : ℤ} (hc : farOk (P.sec k) P.L R κ den ds = true)
    (hsub : cs ⊆ ds) (hw : farCirc (P.sec k) P.L w a cs = true) :
    ∀ e ∈ masks cs,
      IsCirc (u P k κ) (lineEmb (P.sec k) κ) (toVec P.L w) (-(a : ℝ)) e.2 := by
  apply checked_circuits_far _ hw
  intro e he
  apply (cert_circuit_far hc ?_).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  exact List.mem_map_of_mem (hsub hj)

/-- The common loop-pair contribution of both checks with a numerator. -/
private theorem pair_rate {P : Prob} {k K R κ den q b₀ : ℕ} {a b : ℤ} {D : ℤ}
    (h : Context P k K R κ D) {cr cv cw : CircuitList}
    (hl : farLines (P.sec k) P.L κ (some b₀) = true)
    (hc : farOk (P.sec k) P.L R κ den (cr ++ cv ++ cw) = true)
    (hcr : farCirc (P.sec k) P.L [] 1 cr = true)
    (hwt : wtL cr = q) (hwtv : 2 * wtL cv = den) (hwtw : 2 * wtL cw = den)
    (hcv : farCirc (P.sec k) P.L ((P.sec k).var b₀).u a cv = true)
    (hcw : farCirc (P.sec k) P.L ((P.sec k).var b₀).v b cw = true) :
    Rate P k κ q den (fun _ x => |pairAt P k κ b₀ x|) := by
  let v := toVec P.L ((P.sec k).var b₀).u
  let w := toVec P.L ((P.sec k).var b₀).v
  have he := (Bool.and_eq_true_iff.mp hl).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hv : v (Fin.last P.L) = 0 := by
    change (((P.sec k).var b₀).u.getD P.L 0 : ℝ) = 0
    rw [he.1.2, Int.cast_zero]
  have hw : w (Fin.last P.L) = 0 := by
    change (((P.sec k).var b₀).v.getD P.L 0 : ℝ) = 0
    rw [he.2, Int.cast_zero]
  have hcv' := circuits_of_sublist hc (fun _ hi => List.mem_append_left _
    (List.mem_append_right _ hi)) hcv
  have hcw' := circuits_of_sublist hc (fun _ hi => List.mem_append_right _ hi) hcw
  obtain ⟨C, hC⟩ := abs_numerator_le P.L _ _ (u P k κ) (lineEmb (P.sec k) κ) den
    (masks cv) (masks cw) v w (far_den hc) (by rwa [wt_masks]) (by rwa [wt_masks])
    hv hw (fun e he => ⟨_, hcv' e he⟩) (fun e he => ⟨_, hcw' e he⟩)
  have hh := h.term (q := q) (exts := cr) (cs := cv ++ cw) (s := 0) (v := 0) hl
    (by rwa [← List.append_assoc]) hcr (by simp [hwt]) le_rfl le_rfl
  have hg := h.geometry hl hc
  have hh' : Rate P k κ q den (fun _ => cir P k κ den (cv ++ cw)) := by
    simpa only [Real.rpow_zero, one_mul] using hh
  refine (hh'.scale (C := max C 0) (le_max_right _ _)).mono
    (fun x hx => (hg x hx).1.det_pos.le) (fun t ht x hx => ?_)
  have hPair := (hC x (mem_orth.mp hx) (hg x hx).1).1
  rw [← show masks (cv ++ cw) = masks cv ++ masks cw by simp [masks]] at hPair
  exact hPair.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cir_nonneg _ hx))

/-- A zero coefficient needs no certificate for its corresponding term. -/
private theorem rate_optional {P : Prob} {k κ q den : ℕ} {G : ℝ → X P k κ → ℝ}
    {z : ℤ} (h : z = 0 ∨ Rate P k κ q den G) :
    Rate P k κ q den (fun t x => |(z : ℝ)| * G t x) := by
  rcases h with rfl | h
  · simpa using Rate.zero P k κ q den
  · exact h.scale (abs_nonneg _)

/-- The exponent of the square-root terms comes from a half-unit of circuit weight. -/
private theorem half_weight {den q w : ℕ} (hden : 0 < den) (h : 2 * w = 2 * q + den) :
    (w : ℝ) / den = (q : ℝ) / den + 1 - (1 / 2 : ℝ) := by
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hw : 2 * (w : ℝ) = 2 * (q : ℝ) + den := by exact_mod_cast h
  field_simp
  linarith

/-- The second check bounds the centre product using its four circuit contributions. -/
private theorem num_rate {P : Prob} {k K R κ den q b₀ : ℕ} {D : ℤ}
    (h : Context P k K R κ D) {a b : ℤ} {cr cv cw c1 c2 c3 : CircuitList}
    (hl : farLines (P.sec k) P.L κ (some b₀) = true)
    (hc : farOk (P.sec k) P.L R κ den (cr ++ cv ++ cw) = true)
    (hcr : farCirc (P.sec k) P.L [] 1 cr = true)
    (h1 : farCirc (P.sec k) P.L [] 1 c1 = true)
    (h2 : farCirc (P.sec k) P.L [] 1 c2 = true)
    (h3 : farCirc (P.sec k) P.L [] 1 c3 = true)
    (hwt : wtL cr = q) (hwtv : 2 * wtL cv = den) (hwtw : 2 * wtL cw = den)
    (hcv : farCirc (P.sec k) P.L ((P.sec k).var b₀).u a cv = true)
    (hcw : farCirc (P.sec k) P.L ((P.sec k).var b₀).v b cw = true)
    (hc1 : a * b = 0 ∨ wtL c1 = q + den ∧ farOk (P.sec k) P.L R κ den c1 = true)
    (hc2 : a = 0 ∨ 2 * wtL c2 = 2 * q + den ∧ farOk (P.sec k) P.L R κ den (c2 ++ cw) = true)
    (hc3 : b = 0 ∨ 2 * wtL c3 = 2 * q + den ∧ farOk (P.sec k) P.L R κ den (c3 ++ cv) = true) :
    Rate P k κ q den (fun t x => t * |centerAt P k κ b₀ x|) := by
  have hden := far_den hc
  have hd : (0 : ℝ) < den := by exact_mod_cast hden
  have hcv' := circuits_of_sublist hc (fun _ hi => List.mem_append_left _
    (List.mem_append_right _ hi)) hcv
  have hcw' := circuits_of_sublist hc (fun _ hi => List.mem_append_right _ hi) hcw
  obtain ⟨C, hC⟩ := abs_center_mul_le P.L _ _ (u P k κ) (lineEmb (P.sec k) κ) den
    (masks cv) (masks cw) _ _ (-(a : ℝ)) (-(b : ℝ)) hden
    (by rwa [wt_masks]) (by rwa [wt_masks]) hcv' hcw'
  have rr1 : Rate P k κ q den (fun t x => |((a * b : ℤ) : ℝ)| * t) := by
    apply rate_optional (G := fun t _ => t)
    refine hc1.imp_right fun ⟨hw, hok⟩ => ?_
    have hh := h.term (q := q) (exts := c1) (cs := []) (s := 1) (v := 0) hl
      (by rwa [List.append_nil]) h1 (by rw [hw, Nat.cast_add, add_div, div_self hd.ne', sub_zero])
      zero_le_one le_rfl
    simpa [cir, circ, masks] using hh
  have rr2 := rate_optional (z := a) (G := fun t x =>
    t ^ (1 : ℝ) * sch P k κ x ^ (1 / 2 : ℝ) * cir P k κ den cw x)
    (hc2.imp_right fun ⟨hw, hok⟩ =>
      h.term hl hok h2 (half_weight hden hw) zero_le_one (by norm_num))
  have rr3 := rate_optional (z := b) (G := fun t x =>
    t ^ (1 : ℝ) * sch P k κ x ^ (1 / 2 : ℝ) * cir P k κ den cv x)
    (hc3.imp_right fun ⟨hw, hok⟩ =>
      h.term hl hok h3 (half_weight hden hw) zero_le_one (by norm_num))
  have rr4 := h.term (q := q) (exts := cr) (cs := cv ++ cw) (s := 1) (v := 1) hl
    (by rwa [← List.append_assoc]) hcr (by rw [hwt, add_sub_cancel_right])
    zero_le_one zero_le_one
  have hg := h.geometry hl hc
  refine (((rr1.add rr2).add rr3).add rr4 |>.scale (C := max C 0) (le_max_right _ _)).mono
    (fun x hx => (hg x hx).1.det_pos.le) (fun t ht x hx => ?_)
  have ht' : 0 ≤ t := by linarith
  have hc' := hC x (mem_orth.mp hx) (hg x hx).1
  dsimp only at hc'
  simp only [abs_neg, neg_mul_neg] at hc'
  rw [← show masks (cv ++ cw) = masks cv ++ masks cw by simp [masks]] at hc'
  have hbound := mul_le_mul_of_nonneg_left hc' ht'
  have hsum : 0 ≤ |(a : ℝ) * b| + |(a : ℝ)| * √(sch P k κ x) * cir P k κ den cw x +
      |(b : ℝ)| * √(sch P k κ x) * cir P k κ den cv x +
        sch P k κ x * cir P k κ den (cv ++ cw) x := by
    have hR := (hg x hx).2
    have hcv₀ := cir_nonneg (den := den) cv hx
    have hcw₀ := cir_nonneg (den := den) cw hx
    have hvw := cir_nonneg (den := den) (cv ++ cw) hx
    positivity
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left C 0) hsum) ht'
  refine hbound.trans (he.trans_eq ?_)
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow, Int.cast_mul]
  ring

/-- The full numerator amplitude of the second check has a common envelope. -/
private theorem numerator {P : Prob} {k K R κ den q b₀ : ℕ} {D : ℤ}
    (h : Context P k K R κ D) (a b : ℤ) (cr cv cw c1 c2 c3 : CircuitList)
    (hc : farNum (P.sec k) P.L R κ den q b₀ a b cr cv cw c1 c2 c3 = true) :
    Far P K κ q den := by
  simp only [farNum, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hcore, hc1⟩, hc2⟩, hc3⟩ := hc
  obtain ⟨⟨⟨⟨⟨⟨hl, hv⟩, hw⟩, hcv⟩, hcw⟩, hcr⟩, hwt, hok⟩ := hcore
  simp only [farCirc, List.all_append, Bool.and_eq_true] at hcr
  obtain ⟨⟨⟨hcr, h1⟩, h2⟩, h3⟩ := hcr
  apply h.conclude hl hok
  exact ((pair_rate h hl hok hcr hwt hv hw hcv hcw).scale (C := 3) (by norm_num)).add
    ((num_rate h hl hok hcr h1 h2 h3 hwt hv hw hcv hcw hc1 hc2 hc3).scale
      (C := 2) (by norm_num))

/-- A nonzero determinant of an integer matrix has absolute value at least one. -/
private theorem abs_det_ge_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ∃ z : ℤ, A i j = z) (hn : A.det ≠ 0) : 1 ≤ |A.det| := by
  choose z hz using hA
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of z
  have he : (Int.castRingHom ℝ).mapMatrix Z = A := by
    ext i j
    exact (hz i j).symm
  have hh := (Int.castRingHom ℝ).map_det Z
  change (Z.det : ℝ) = ((Int.castRingHom ℝ).mapMatrix Z).det at hh
  rw [he] at hh
  have hz₀ : Z.det ≠ 0 := by
    intro h
    apply hn
    rw [← hh, h, Int.cast_zero]
  have hz₁ : (1 : ℤ) ≤ |Z.det| := by
    have := abs_pos.mpr hz₀
    omega
  rw [← hh, ← Int.cast_abs]
  exact_mod_cast hz₁

/-- Loop rows are integral, so a nonzero loop determinant has absolute value at least one. -/
private theorem loop_det_ge_one {P : Prob} {k κ : ℕ} (s : Fin P.L → Fin (Dim P k κ))
    (hs : (of fun j => loopVec (u P k κ (s j))).det ≠ 0) :
    1 ≤ |(of fun j => loopVec (u P k κ (s j))).det| :=
  abs_det_ge_one _ (fun _ _ => ⟨_, rfl⟩) hs

/-- Adjoining any integer row again gives a determinant with integral value. -/
private theorem ext_det_ge_one {P : Prob} {k κ : ℕ} (s : Fin P.L → Fin (Dim P k κ))
    (w : List ℤ)
    (hs : (of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ)
      (fun j => u P k κ (s j)) (toVec P.L w))).det ≠ 0) :
    1 ≤ |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ)
      (fun j => u P k κ (s j)) (toVec P.L w))).det| := by
  apply abs_det_ge_one _ _ hs
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [of_apply, Fin.snoc_last]
    exact ⟨_, rfl⟩
  · simp only [of_apply, Fin.snoc_castSucc]
    exact ⟨_, rfl⟩

/-- A scalar bounded by both one and a nonnegative number is bounded by an intermediate power. -/
private theorem le_intermediate_power {y z γ : ℝ} (hz : 0 ≤ z) (hy₁ : y ≤ 1)
    (hyz : y ≤ z) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : y ≤ z ^ γ := by
  by_cases h : 1 ≤ z
  · exact hy₁.trans (Real.one_le_rpow h hγ)
  · exact hyz.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hz (le_of_not_ge h) hγ hγ₁)

/-- The circuit consisting of one selected line has exactly the inverse weight of that line. -/
private theorem cir_single {P : Prob} {k κ den r : ℕ} (i : Fin (Dim P k κ)) (x : X P k κ) :
    cir P k κ den [(r, [((lineEmb (P.sec k) κ i : ℕ), 1)])] x =
      (x i)⁻¹ ^ ((r : ℝ) / den) := by
  unfold cir circ masks invSum
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  have he (j : Fin (Dim P k κ)) :
      (maskOf [(lineEmb (P.sec k) κ i : ℕ)]).testBit (lineEmb (P.sec k) κ j) = true ↔
        j = i := by
    rw [mask_bit, List.mem_singleton]
    exact ⟨fun h => (lineEmb (P.sec k) κ).injective (Fin.ext h), fun h => by rw [h]⟩
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The unit-minor hypotheses control the inserted product via its distinguished line. -/
private theorem product_center {P : Prob} {k κ b₀ i : ℕ} {c : ℤ}
    (j : Fin (Dim P k κ)) (hj : (lineEmb (P.sec k) κ j : ℕ) = i)
    (hi : ((P.sec k).var i).u.getD P.L 0 = 0)
    (hv : ((P.sec k).var b₀).u.getD P.L 0 = 0)
    (hc : ∀ l < P.L, ((P.sec k).var b₀).u.getD l 0 = c * ((P.sec k).var i).u.getD l 0)
    (hm : ∀ s : Fin P.L → Fin (P.sec k).N,
      ∀ w ∈ [(P.sec k).var i, ⟨0, 0, ((P.sec k).var b₀).v, []⟩],
      |(of fun l => loopVec (P.vecs k (s l))).det| ≤ 1 ∧
      |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ) (fun l => P.vecs k (s l))
        (w.vec P.L))).det| ≤ 1)
    {x : X P k κ} (hx : ∀ l, 0 < x l) (hp : (loopBlock (Q P k κ x)).PosDef)
    (hR : 0 ≤ sch P k κ x) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |centerAt P k κ b₀ x| ≤ |(c : ℝ)| * (sch P k κ x / x j) ^ γ := by
  let v := toVec P.L ((P.sec k).var b₀).u
  let w := toVec P.L ((P.sec k).var b₀).v
  let U := u P k κ
  have hlast : U j (Fin.last P.L) = 0 := by
    simp only [U, u, Function.comp_apply, Prob.vecs, Var.vec, Fin.val_last, hj, hi, Int.cast_zero]
  have hv' : v = (c : ℝ) • U j := by
    funext l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [v, toVec, Fin.val_last, hv, Int.cast_zero, Pi.smul_apply, hlast, smul_zero]
    · simp only [v, toVec, U, u, Function.comp_apply, Prob.vecs, Var.vec, Fin.val_castSucc,
        Pi.smul_apply, smul_eq_mul, hj, hc l l.isLt, Int.cast_mul]
  have hminor (s : Fin P.L → Fin (Dim P k κ)) :=
    hm (lineEmb (P.sec k) κ ∘ s) ((P.sec k).var i) (by simp)
  have hrow : U j = toVec P.L ((P.sec k).var i).u := by
    funext l
    simp only [U, u, Function.comp_apply, Prob.vecs, Var.vec, toVec, hj]
  have hsmall (s : Fin P.L → Fin (Dim P k κ)) :
      |(of fun l => loopVec (U (s l))).det| *
          |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ)
            (fun l => U (s l)) (U j))).det| ≤
        1 * (of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ)
          (fun l => U (s l)) (U j))).det ^ 2 := by
    let z := (of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ) (fun l => U (s l)) (U j))).det
    change |(of fun l => loopVec (U (s l))).det| * |z| ≤ 1 * z ^ 2
    by_cases h : z = 0
    · simp [h]
    · have hz := ext_det_ge_one (P := P) (k := k) (κ := κ) s ((P.sec k).var i).u
        (by simpa only [z, hrow] using h)
      have hz' : 1 ≤ |z| := by simpa only [z, hrow] using hz
      rw [one_mul, ← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right ((hminor s).1.trans hz') (abs_nonneg _)
  have hSch := abs_mul_centerVal_le P.L _ U x j 1 hx hp zero_le_one hlast hsmall
  rw [abs_mul, abs_of_pos (hx j), one_mul] at hSch
  have hline : |centerVal (Q P k κ x) (U j)| ≤ sch P k κ x / x j :=
    (le_div_iff₀ (hx j)).mpr (by simpa only [mul_comm] using hSch)
  have hB (w' : List ℤ)
      (he : ∀ s : Fin P.L → Fin (Dim P k κ),
        |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ)
          (fun l => U (s l)) (toVec P.L w'))).det| ≤ 1) :
      |centerVal (Q P k κ x) (toVec P.L w')| ≤ 1 := by
    apply abs_centerVal_le_of_bases (fun i => (hx i).le) (u := U) rfl hp.det_pos
    intro s hs
    rw [one_mul]
    exact (he s).trans (loop_det_ge_one s hs)
  have hU : |centerVal (Q P k κ x) (U j)| ≤ 1 := by
    rw [hrow]
    exact hB _ (fun s => (hminor s).2)
  have hW : |centerVal (Q P k κ x) w| ≤ 1 :=
    hB _ (fun s => (hm (lineEmb (P.sec k) κ ∘ s)
      ⟨0, 0, ((P.sec k).var b₀).v, []⟩ (by simp)).2)
  have hpow := le_intermediate_power (div_nonneg hR (hx j).le) hU hline hγ hγ₁
  have hlinear : centerVal (Q P k κ x) v = (c : ℝ) * centerVal (Q P k κ x) (U j) := by
    rw [hv']
    have hloop : loopVec ((c : ℝ) • U j) = (c : ℝ) • loopVec (U j) := rfl
    simp only [centerVal, hloop, smul_dotProduct, Pi.smul_apply, smul_eq_mul, mul_sub]
  change |centerVal (Q P k κ x) v * centerVal (Q P k κ x) w| ≤ _
  rw [hlinear, abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hW (abs_nonneg _)).trans (by simpa only [mul_one] using hpow)

/-- The third check combines the loop-pair bound with the distinguished line estimate. -/
private theorem product {P : Prob} {k K R κ den q b₀ i r : ℕ} {D : ℤ}
    (h : Context P k K R κ D) (c a b : ℤ) (cr cv cw c1 : CircuitList)
    (hm : ∀ s : Fin P.L → Fin (P.sec k).N,
      ∀ w ∈ [(P.sec k).var i, ⟨0, 0, ((P.sec k).var b₀).v, []⟩],
      |(of fun l => loopVec (P.vecs k (s l))).det| ≤ 1 ∧
      |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ) (fun l => P.vecs k (s l))
        (w.vec P.L))).det| ≤ 1)
    (hc : farProd (P.sec k) P.L R κ den q b₀ i r c a b cr cv cw c1 = true) :
    Far P K κ q den := by
  simp only [farProd, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq,
    Nat.ble_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hcore, hlast⟩, hprop⟩, hr⟩, hsum⟩, hc1⟩ := hc
  obtain ⟨⟨⟨hcore, hok⟩, hi⟩, hsel⟩ := hcore
  obtain ⟨⟨⟨⟨⟨⟨hl, hv⟩, hw⟩, hcv⟩, hcw⟩, hext⟩, hwt⟩ := hcore
  simp only [farCirc, List.all_append, Bool.and_eq_true] at hext
  obtain ⟨hcr, h1⟩ := hext
  have denpos : (0 : ℝ) < den := by exact_mod_cast far_den hok
  let γ : ℝ := (r : ℝ) / den
  have hγ : 0 ≤ γ := by positivity
  have hγ₁ : γ ≤ 1 := (div_le_one denpos).mpr (by exact_mod_cast hr)
  let ii : Fin (P.sec k).N := ⟨i, hi⟩
  obtain ⟨j, hj⟩ := (selected_iff ii).mpr hsel
  have hj' : (lineEmb (P.sec k) κ j : ℕ) = i := congrArg Fin.val hj
  have hwt₁ : (wtL c1 : ℝ) / den = (q : ℝ) / den + 1 - γ := by
    have he : (wtL c1 : ℝ) + r = (q : ℝ) + den := by exact_mod_cast hsum
    dsimp [γ]
    field_simp
    linarith
  have hg := h.geometry hl hok
  have hl0 := (Bool.and_eq_true_iff.mp hl).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl0
  have hrate := h.term (q := q) (s := 1) (v := γ) hl hc1 h1 hwt₁ zero_le_one hγ
  have hCenter : Rate P k κ q den (fun t x => t * |centerAt P k κ b₀ x|) := by
    refine (hrate.scale (abs_nonneg (c : ℝ))).mono
      (fun x hx => (hg x hx).1.det_pos.le) (fun t ht x hx => ?_)
    have hR := (hg x hx).2
    have hx' := mem_orth.mp hx
    have he := product_center j hj' hlast hl0.1.2 hprop hm hx' (hg x hx).1 hR hγ hγ₁
    refine (mul_le_mul_of_nonneg_left he (by linarith)).trans_eq ?_
    rw [Real.rpow_one, Real.div_rpow hR (hx' j).le,
      ← hj', cir_single, Real.inv_rpow (hx' j).le, div_eq_mul_inv]
    ring
  apply h.conclude hl hok
  exact ((pair_rate h hl hok hcr hwt hv hw hcv hcw).scale (C := 3) (by norm_num)).add
    (hCenter.scale (C := 2) (by norm_num))

end FarLabel

open FarLabel in
/-- The rates at infinity from the three checks. -/
theorem far_rate :
  ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  let P' : Prob := ⟨L, -1, 0, secs.map (noExt L)⟩
  ∀ (k K : ℕ) (D : ℤ) (R κ den q : ℕ), P₀.Shell k 0 D → P'.Shell k 0 D →
    (∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) →
    (∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k) → (P.sec k).N + (P.sec k).M = K →
    κ / 16 ^ K = k → rankOk (P.sec k).N (P.bases k) R = true →
    (∀ cr, farPlain (P.sec k) L R κ den q cr = true → Far P K κ q den) ∧
    (∀ (b₀ : ℕ) (a b : ℤ) (cr cv cw c1 c2 c3 : List (ℕ × List (ℕ × ℤ))),
      farNum (P.sec k) L R κ den q b₀ a b cr cv cw c1 c2 c3 = true → Far P K κ q den) ∧
    ∀ (b₀ i r : ℕ) (c a b : ℤ) (cr cv cw c1 : List (ℕ × List (ℕ × ℤ))),
      (∀ s : Fin L → Fin (P.sec k).N, ∀ w ∈ [(P.sec k).var i, ⟨0, 0, ((P.sec k).var b₀).v, []⟩],
        |(of fun j => QED.DimReg.loopVec (P.vecs k (s j))).det| ≤ 1 ∧
        |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun j => P.vecs k (s j))
          (w.vec L))).det| ≤ 1) →
      farProd (P.sec k) L R κ den q b₀ i r c a b cr cv cw c1 = true → Far P K κ q den := by
  intro L secs P₀ P P' k K D R κ den q hs hs' hb hf hK hk hr
  have h : Context P k K R κ D := ⟨hs, hs', rfl, rfl, hb, hf, hK, hk, hr⟩
  exact ⟨plain h, fun _ => numerator h, fun _ _ _ => product h⟩

end

end QED.FourLoop.Ends

end
