/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerBlockValue
public import QED.FourLoop.SetOneD.Num.InnerSingle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The subtraction terms with an inner loop that contains both photons, in the dimension `d`

There are 17 such terms. Each is a weight of the inner loop times the loop with one mass insertion,
or times the loop without insertion or its derivative in a line (`TermForms`).

* `both_integrable`: the pieces of these terms are integrable over the electron parameters;
* `both_sum`: their sum is the loop with one mass insertion times `markTotal` for both orders of the
  photons and a product of two factors `power`. The loops without insertion cancel by the Ward
  identities.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (Valued LineDeriv merged only classTable classCount
  bothTerms)

noncomputable section

variable {S : Data} {k : ℕ} {T : Term} {t : ℝ × ℝ} {d s : ℝ}

/-- The word of the loop without photon and without insertion. -/
abbrev bareWord : List (Letter 0) := [.leg]

/-- The word of the loop without photon and with one mass insertion. -/
abbrev markedWord : List (Letter 0) := [.leg, .mass]

/-! ### The two kinds of terms -/

/-- A self-energy with both photons in the lines 2, 3, 4. -/
theorem self_both (h : TermForm d S k T) (ht : t ∈ quadrant) (hs : 0 < s) (h0 : 0 < d) (h4 : d ≤ 4)
    {M X : (Fin 3 → ℝ) → ℝ} {m x : ℝ} (hM : Valued M m) (hX : Valued X x)
    (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum =
      M ![α 2, α 3, α 4] * loopPart d markedWord (traceTable markedWord) ![] s ![α 0, α 1, α 5] +
        X ![α 2, α 3, α 4] *
          loopPart d bareWord (cutTable 1 (traceTable bareWord)) ![] s ![α 0, α 1 + α 5]) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧ pieceInt d (only S k) t s =
      Real.exp (-(t.1 + t.2)) * (m * wordInt d 3 markedWord ![] s - x * wordInt d 2 bareWord ![] s)
          / s := by
  have hb : Function.Bijective (Sum.elim ![2, 3, 4] ![0, 1, 5] : Fin 3 ⊕ Fin 3 → Fin 6) := by
    decide
  have h1 := (Valued.of_integrable (single_line h0 h4 (l := markedWord) (by decide)
      hs 0).int).block
      hM _ _ hb
  have h2 := ((none_line h0 h4 hs 1).valued 2).block hX _ _ hb
  rw [← hi]
  refine term_valued h ht hs (((h1.add h2).congr fun α => ?_).value ?_)
  · have e1 : (fun i => α ((![2, 3, 4] : Fin 3 → Fin 6) i)) = ![α 2, α 3, α 4] := by
      funext i
      fin_cases i <;> rfl
    have e2 : (fun i => α ((![0, 1, 5] : Fin 3 → Fin 6) i)) = ![α 0, α 1, α 5] := by
      funext i
      fin_cases i <;> rfl
    have e3 : merged 2 1 ![α 0, α 1, α 5] = ![α 0, α 1 + α 5] := by
      funext i
      fin_cases i <;> simp [merged]; rfl
    rw [hv, e1, e2, e3]
    rfl
  · ring

/-- A vertex with both photons in the lines `a`; the lines of the remaining loop are `c`. -/
theorem vertex_both (h : TermForm d S k T) (ht : t ∈ quadrant) (hs : 0 < s) (h0 : 0 < d)
    (h4 : d ≤ 4)
    {W : (Fin 4 → ℝ) → ℝ} {w : ℝ} (hW : Valued W w) (a : Fin 4 → Fin 6) (c c' : Fin 6)
    (hb : Function.Bijective (Sum.elim a ![c, c'])) (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum =
      W (fun i => α (a i)) * loopPart d bareWord (traceTable bareWord) ![] s ![α c, α c']) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧ pieceInt d (only S k) t s =
      Real.exp (-(t.1 + t.2)) * (w * wordInt d 2 bareWord ![] s) / s := by
  rw [← hi]
  refine term_valued h ht hs (((Valued.of_integrable (none_line h0 h4 hs 0).int).block hW a ![c, c']
      hb).congr
    fun α => ?_)
  have e : (fun i => α ((![c, c'] : Fin 2 → Fin 6) i)) = ![α c, α c'] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, e]

/-! ### The 17 terms -/

section Terms

variable (hT : TermForms d) (h3 : 11 / 3 < d) (h4 : d < 4) (ht : t ∈ quadrant) (hs : 0 < s)

include hT h3 h4 ht hs

theorem both_001212_2 : IntegrableOn (fun α => piece d (only (classTable 1) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 1) 2) t s = Real.exp (-(t.1 + t.2)) *
      ((∫ x in posT 3, crossedMark d t.1 t.2 x) * wordInt d 3 markedWord ![] s -
        crossedWaveValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  self_both (hT 1 1 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
    (.of_integrable (crossed_integrable h3 h4 ht.1 ht.2))
    (.of_integrable (crossedWave_integrable (by linarith) ht.1 ht.2)) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001212_4 : IntegrableOn (fun α => piece d (only (classTable 1) 4) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 1) 4) t s = Real.exp (-(t.1 + t.2)) *
      (markOne d * waveOne d * (power d t.1 * power d t.2) *
        wordInt d 3 markedWord ![] s -
          waveOne d ^ 2 * (power d t.1 * power d t.2) * wordInt d 2 bareWord ![] s) / s :=
  self_both (hT 1 3 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (vertex_mark_valued (by linarith) ht.1
      ht.2)
    (vertex_wave_valued (by linarith) ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001212_5 : IntegrableOn (fun α => piece d (only (classTable 1) 5) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 1) 5) t s = Real.exp (-(t.1 + t.2)) *
      (markOne d * waveOne d * (power d t.1 * power d t.2) *
        wordInt d 3 markedWord ![] s -
          waveOne d ^ 2 * (power d t.1 * power d t.2) * wordInt d 2 bareWord ![] s) / s :=
  self_both (hT 1 4 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (mark_vertex_valued (by linarith) ht.1
      ht.2)
    (wave_vertex_valued (by linarith) ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001221_1 : IntegrableOn (fun α => piece d (only (classTable 2) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 2) 1) t s = Real.exp (-(t.1 + t.2)) *
      ((∫ x in posT 3, nestedMark d t.1 t.2 x) * wordInt d 3 markedWord ![] s -
        nestedWaveValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  self_both (hT 2 0 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
    (.of_integrable (nestedMark_integrable (by linarith) h4 ht.1 ht.2))
    (.of_integrable (nestedWave_integrable (by linarith) h4.le ht.1 ht.2)) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001221_3 : IntegrableOn (fun α => piece d (only (classTable 2) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 2) 3) t s = Real.exp (-(t.1 + t.2)) *
      ((∫ x in posT 3, subMark d t.1 t.2 (x 0 + x 2) (x 1)) *
        wordInt d 3 markedWord ![] s -
          -waveOne d ^ 2 * (power d t.1 * power d t.2) * wordInt d 2 bareWord ![] s) / s :=
  self_both (hT 2 2 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le (.of_integrable
      (subMark_integral (by linarith) ht.1 ht.2).1)
    (subWave_valued (by linarith) ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_010122_2 : IntegrableOn (fun α => piece d (only (classTable 3) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 3) 2) t s =
      Real.exp (-(t.1 + t.2)) * (outerValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 3 1 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (outer_valued (by linarith) h4.le ht.1
      ht.2) ![3, 4, 5, 0] 1 2 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010122_5 : IntegrableOn (fun α => piece d (only (classTable 3) 5) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 3) 5) t s =
      Real.exp (-(t.1 + t.2)) * (-waveOne d ^ 2 * (power d t.1 * power d t.2) *
        wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 3 4 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (selfVertex_valued (by linarith) ht.1
      ht.2) ![3, 4, 5, 0] 1 2
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_1 : IntegrableOn (fun α => piece d (only (classTable 4) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 4) 1) t s =
      Real.exp (-(t.1 + t.2)) * (endValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 4 0 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (end_valued (by linarith) ht.1 ht.2)
      ![1, 3, 4, 2] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_3 : IntegrableOn (fun α => piece d (only (classTable 4) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 4) 3) t s =
      Real.exp (-(t.1 + t.2)) * (endValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 4 2 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (end_valued (by linarith) ht.1 ht.2)
      ![5, 4, 3, 0] 1 2 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_4 : IntegrableOn (fun α => piece d (only (classTable 4) 4) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 4) 4) t s =
      Real.exp (-(t.1 + t.2)) * (waveOne d ^ 2 * (power d t.1 * power d t.2) *
        wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 4 3 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (vertices_valued (by linarith) ht.1
      ht.2) ![3, 4, 1, 2] 0 5
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_5 : IntegrableOn (fun α => piece d (only (classTable 4) 5) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 4) 5) t s =
      Real.exp (-(t.1 + t.2)) * (waveOne d ^ 2 * (power d t.1 * power d t.2) *
        wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 4 4 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (vertices_valued (by linarith) ht.1
      ht.2) ![3, 4, 5, 0] 1 2
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012012_1 : IntegrableOn (fun α => piece d (only (classTable 6) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 6) 1) t s =
      Real.exp (-(t.1 + t.2)) * (midValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 6 0 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (mid_valued (by linarith) ht.1 ht.2)
      ![1, 2, 4, 3] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012012_2 : IntegrableOn (fun α => piece d (only (classTable 6) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 6) 2) t s =
      Real.exp (-(t.1 + t.2)) * (midValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 6 1 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (mid_valued (by linarith) ht.1 ht.2)
      ![4, 5, 1, 0] 2 3 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_1 : IntegrableOn (fun α => piece d (only (classTable 7) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 1) t s =
      Real.exp (-(t.1 + t.2)) * (innerValue d t.1 t.2 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 7 0 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (inner_valued (by linarith) h4.le ht.1
      ht.2) ![1, 2, 4, 3] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_3 : IntegrableOn (fun α => piece d (only (classTable 7) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 3) t s =
      Real.exp (-(t.1 + t.2)) * (innerValue d t.2 t.1 * wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 7 2 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (inner_valued (by linarith) h4.le ht.2
      ht.1) ![4, 5, 1, 0] 2 3 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_5 : IntegrableOn (fun α => piece d (only (classTable 7) 5) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 5) t s =
      Real.exp (-(t.1 + t.2)) * (waveOne d ^ 2 * (power d t.1 * power d t.2) *
        wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 7 4 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (vertices_valued (by linarith) ht.1
      ht.2) ![2, 3, 1, 4] 0 5
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_7 : IntegrableOn (fun α => piece d (only (classTable 7) 7) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 7) t s =
      Real.exp (-(t.1 + t.2)) * (waveOne d ^ 2 * (power d t.2 * power d t.1) *
        wordInt d 2 bareWord ![] s) / s :=
  vertex_both (hT 7 6 (Nat.le_of_ble_eq_true rfl)) ht hs (by linarith) h4.le
      (vertices_valued (by linarith) ht.2
      ht.1) ![5, 0, 4, 1] 2 3
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

end Terms

/-! ### The sum -/

/-- **The 17 terms are integrable over the electron parameters.** -/
theorem both_integrable (hT : TermForms d) (h3 : 11 / 3 < d) (h4 : d < 4) :
    GroupIntegrable d bothTerms := by
  intro i k hk t ht s hs
  fin_cases i <;> simp only [bothTerms] at hk <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  · rcases hk with rfl | rfl | rfl
    exacts [(both_001212_2 hT h3 h4 ht hs).1, (both_001212_4 hT h3 h4 ht hs).1,
      (both_001212_5 hT h3 h4 ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_001221_1 hT h3 h4 ht hs).1, (both_001221_3 hT h3 h4 ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_010122_2 hT h3 h4 ht hs).1, (both_010122_5 hT h3 h4 ht hs).1]
  · rcases hk with rfl | rfl | rfl | rfl
    exacts [(both_010212_1 hT h3 h4 ht hs).1, (both_010212_3 hT h3 h4 ht hs).1,
      (both_010212_4 hT h3 h4 ht hs).1, (both_010212_5 hT h3 h4 ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_012012_1 hT h3 h4 ht hs).1, (both_012012_2 hT h3 h4 ht hs).1]
  · rcases hk with rfl | rfl | rfl | rfl
    exacts [(both_012021_1 hT h3 h4 ht hs).1, (both_012021_3 hT h3 h4 ht hs).1,
      (both_012021_5 hT h3 h4 ht hs).1, (both_012021_7 hT h3 h4 ht hs).1]

/-- **The sum of the 17 terms with an inner loop that contains both photons.** -/
theorem both_sum (hT : TermForms d) (h3 : 11 / 3 < d) (h4 : d < 4) (ht : t ∈ quadrant)
    (hs : 0 < s) : groupSum d bothTerms t s =
      Real.exp (-(t.1 + t.2)) * (2 * (markTotal d t.1 t.2 + markTotal d t.2 t.1) +
        8 * markOne d * waveOne d * (power d t.1 * power d t.2)) *
          wordInt d 3 markedWord ![] s / s := by
  have ht' : t.swap ∈ quadrant := ⟨ht.2, ht.1⟩
  have w1 := crossed_ward (d := d) (by linarith) ht.1 ht.2
  have w2 := crossed_ward (d := d) (by linarith) ht.2 ht.1
  have n1 := nested_ward (d := d) (by linarith) h4.le ht.1 ht.2
  have n2 := nested_ward (d := d) (by linarith) h4.le ht.2 ht.1
  change endValue d t.1 t.2 + midValue d t.1 t.2 + endValue d t.2 t.1 =
    crossedWaveValue d t.1 t.2 at w1
  change endValue d t.2 t.1 + midValue d t.2 t.1 + endValue d t.1 t.2 =
    crossedWaveValue d t.2 t.1 at w2
  change 2 * outerValue d t.1 t.2 + innerValue d t.1 t.2 = nestedWaveValue d t.1 t.2 at n1
  change 2 * outerValue d t.2 t.1 + innerValue d t.2 t.1 = nestedWaveValue d t.2 t.1 at n2
  rw [markTotal_split h3 h4 ht.1 ht.2, markTotal_split h3 h4 ht.2 ht.1]
  rw [groupSum, Fin.sum_univ_eight]
  simp only [bothTerms, classCount, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [(both_001212_2 hT h3 h4 ht hs).2, (both_001212_4 hT h3 h4 ht hs).2,
      (both_001212_5 hT h3 h4 ht hs).2,
    (both_001221_1 hT h3 h4 ht hs).2, (both_001221_3 hT h3 h4 ht hs).2,
        (both_010122_2 hT h3 h4 ht hs).2,
    (both_010122_5 hT h3 h4 ht hs).2, (both_010212_1 hT h3 h4 ht hs).2,
        (both_010212_3 hT h3 h4 ht hs).2,
    (both_010212_4 hT h3 h4 ht hs).2, (both_010212_5 hT h3 h4 ht hs).2,
        (both_012012_1 hT h3 h4 ht hs).2,
    (both_012012_2 hT h3 h4 ht hs).2, (both_012021_1 hT h3 h4 ht hs).2,
        (both_012021_3 hT h3 h4 ht hs).2,
    (both_012021_5 hT h3 h4 ht hs).2, (both_012021_7 hT h3 h4 ht hs).2,
    (both_001212_2 hT h3 h4 ht' hs).2, (both_001212_4 hT h3 h4 ht' hs).2,
    (both_001212_5 hT h3 h4 ht' hs).2, (both_001221_1 hT h3 h4 ht' hs).2,
    (both_001221_3 hT h3 h4 ht' hs).2, (both_010122_2 hT h3 h4 ht' hs).2,
    (both_010122_5 hT h3 h4 ht' hs).2, (both_010212_1 hT h3 h4 ht' hs).2,
    (both_010212_3 hT h3 h4 ht' hs).2, (both_010212_4 hT h3 h4 ht' hs).2,
    (both_010212_5 hT h3 h4 ht' hs).2, (both_012012_1 hT h3 h4 ht' hs).2,
    (both_012012_2 hT h3 h4 ht' hs).2, (both_012021_1 hT h3 h4 ht' hs).2,
    (both_012021_3 hT h3 h4 ht' hs).2, (both_012021_5 hT h3 h4 ht' hs).2,
    (both_012021_7 hT h3 h4 ht' hs).2]
  simp only [Prod.fst_swap, Prod.snd_swap, ← w1, ← w2, ← n1, ← n2]
  rw [add_comm t.2 t.1, mul_comm (power d t.2)]
  generalize power d t.1 * power d t.2 = p
  push_cast
  ring

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
