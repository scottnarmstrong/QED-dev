/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerBlockValue
public import QED.FourLoop.SetOneD.InnerClasses
public import QED.FourLoop.SetOneD.InnerGroups
public import QED.FourLoop.SetOneD.InnerLineDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The subtraction terms with an inner loop that contains both photons

There are 17 such terms. Each is a weight of the inner loop times the loop with one mass insertion,
or times the loop without insertion or its derivative in a line (`TermForms`).

* `both_integrable`: the pieces of these terms are integrable over the electron parameters;
* `both_sum`: their sum is the loop with one mass insertion times
  `singularTwo (tableRatio + 3 / 16)`. The loops without insertion cancel by the Ward identities.

The only hypothesis is the form of the terms (`TermForms`). The integration by parts in the loop
without insertion is `bareDeriv`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.FourLoop.Nested
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {S : Data} {k : ℕ} {T : Term} {t : ℝ × ℝ} {s : ℝ}

/-- The word of the loop without photon and without insertion. -/
abbrev bareWord : List (Letter 0) := [.leg]

/-- The word of the loop without photon and with one mass insertion. -/
abbrev markedWord : List (Letter 0) := [.leg, .mass]

/-- The loop with the table `cutTable` is the derivative of the loop without insertion in its second
line, with the integrability that integration by parts needs. -/
def BareDeriv (s : ℝ) : Prop :=
  LineDeriv (q := 2) 1 (loopPart bareWord (plainTable bareWord) ![] s)
    (loopPart bareWord (cutTable 1 (plainTable bareWord)) ![] s)

theorem bareDeriv (hs : 0 < s) : BareDeriv s :=
  loopPart_lineDeriv (t := ![]) bareWord (by norm_num) le_rfl (by norm_num)
    (show Fits 2 2 (plainTable bareWord) by decide +kernel) (fun i => i.elim0) hs 1

/-- The integral of the loop without insertion. -/
def bareValue (s : ℝ) : ℝ := ∫ β in posT 2, loopPart bareWord (plainTable bareWord) ![] s β

/-- The integral of the loop with one insertion. -/
def markedValue (s : ℝ) : ℝ := ∫ β in posT 3, loopPart markedWord (massTable markedWord) ![] s β

theorem marked_integrable (hs : 0 < s) :
    IntegrableOn (loopPart (m := 3) markedWord (massTable markedWord) ![] s) (posT 3) := by
  have h := Copies.noneRest_integrable 1 (.inl rfl) markedWord (by decide) s hs.le
  simp only [mass_loopPart] at h
  exact h

/-! ### The two kinds of terms -/

/-- A self-energy with both photons in the lines 2, 3, 4. -/
theorem self_both (h : TermForm S k T) (ht : t ∈ quadrant) (hs : 0 < s) (hL : BareDeriv s)
    {M X : (Fin 3 → ℝ) → ℝ} {m x : ℝ} (hM : Valued M m) (hX : Valued X x)
    (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum =
      M ![α 2, α 3, α 4] * loopPart markedWord (massTable markedWord) ![] s ![α 0, α 1, α 5] +
        X ![α 2, α 3, α 4] *
          loopPart bareWord (cutTable 1 (plainTable bareWord)) ![] s ![α 0, α 1 + α 5]) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧ pieceInt (only S k) t s =
      Real.exp (-(t.1 + t.2)) * (m * markedValue s - x * bareValue s) / s := by
  have hb : Function.Bijective (Sum.elim ![2, 3, 4] ![0, 1, 5] : Fin 3 ⊕ Fin 3 → Fin 6) := by
    decide
  have h1 := (Valued.of_integrable (marked_integrable hs)).block hM _ _ hb
  have h2 := (hL.valued 2).block hX _ _ hb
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
  · rw [markedValue, bareValue]
    ring

/-- A vertex with both photons in the lines `a`; the lines of the remaining loop are `c`. -/
theorem vertex_both (h : TermForm S k T) (ht : t ∈ quadrant) (hs : 0 < s) (hL : BareDeriv s)
    {W : (Fin 4 → ℝ) → ℝ} {w : ℝ} (hW : Valued W w) (a : Fin 4 → Fin 6) (c c' : Fin 6)
    (hb : Function.Bijective (Sum.elim a ![c, c'])) (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum =
      W (fun i => α (a i)) * loopPart bareWord (plainTable bareWord) ![] s ![α c, α c']) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧ pieceInt (only S k) t s =
      Real.exp (-(t.1 + t.2)) * (w * bareValue s) / s := by
  rw [← hi]
  refine term_valued h ht hs (((Valued.of_integrable hL.int).block hW a ![c, c'] hb).congr
    fun α => ?_)
  have e : (fun i => α ((![c, c'] : Fin 2 → Fin 6) i)) = ![α c, α c'] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, e]

/-! ### The 17 terms -/

section Terms

variable (hT : TermForms) (hL : BareDeriv s) (ht : t ∈ quadrant) (hs : 0 < s)

include hT hL ht hs

theorem both_001212_2 : IntegrableOn (fun α => piece (only (classTable 1) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 1) 2) t s = Real.exp (-(t.1 + t.2)) *
      ((∫ x in posT 3, crossedWeight t.1 t.2 x) * markedValue s -
        crossedWaveValue t.1 t.2 * bareValue s) / s :=
  self_both (hT 1 1 (by decide)) ht hs hL
    (.of_integrable (crossed_integrable ht.1 ht.2))
    (.of_integrable (crossedWave_integrable ht.1 ht.2)) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001212_4 : IntegrableOn (fun α => piece (only (classTable 1) 4) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 1) 4) t s = Real.exp (-(t.1 + t.2)) *
      (-3 / (t.1 * t.2) * markedValue s - 1 / (t.1 * t.2) * bareValue s) / s :=
  self_both (hT 1 3 (by decide)) ht hs hL (vertex_mark_valued ht.1 ht.2)
    (vertex_wave_valued ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001212_5 : IntegrableOn (fun α => piece (only (classTable 1) 5) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 1) 5) t s = Real.exp (-(t.1 + t.2)) *
      (-3 / (t.1 * t.2) * markedValue s - 1 / (t.1 * t.2) * bareValue s) / s :=
  self_both (hT 1 4 (by decide)) ht hs hL (mark_vertex_valued ht.1 ht.2)
    (wave_vertex_valued ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001221_1 : IntegrableOn (fun α => piece (only (classTable 2) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 2) 1) t s = Real.exp (-(t.1 + t.2)) *
      ((∫ x in posT 3, nestedWeight t.1 t.2 x) * markedValue s -
        nestedWaveValue t.1 t.2 * bareValue s) / s :=
  self_both (hT 2 0 (by decide)) ht hs hL
    (.of_integrable (nested_integrable ht.1 ht.2))
    (.of_integrable (nestedWave_integrable ht.1 ht.2)) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_001221_3 : IntegrableOn (fun α => piece (only (classTable 2) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 2) 3) t s = Real.exp (-(t.1 + t.2)) *
      (-9 / (t.1 * t.2) * markedValue s - -1 / (t.1 * t.2) * bareValue s) / s :=
  self_both (hT 2 2 (by decide)) ht hs hL (innerMark_valued ht.1 ht.2)
    (innerWave_valued ht.1 ht.2) rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      rfl

theorem both_010122_2 : IntegrableOn (fun α => piece (only (classTable 3) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 3) 2) t s =
      Real.exp (-(t.1 + t.2)) * (outerValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 3 1 (by decide)) ht hs hL (outer_valued ht.1 ht.2) ![3, 4, 5, 0] 1 2 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010122_5 : IntegrableOn (fun α => piece (only (classTable 3) 5) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 3) 5) t s =
      Real.exp (-(t.1 + t.2)) * (-1 / (t.1 * t.2) * bareValue s) / s :=
  vertex_both (hT 3 4 (by decide)) ht hs hL (selfVertex_valued ht.1 ht.2) ![3, 4, 5, 0] 1 2
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_1 : IntegrableOn (fun α => piece (only (classTable 4) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 4) 1) t s =
      Real.exp (-(t.1 + t.2)) * (endValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 4 0 (by decide)) ht hs hL (end_valued ht.1 ht.2) ![1, 3, 4, 2] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_3 : IntegrableOn (fun α => piece (only (classTable 4) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 4) 3) t s =
      Real.exp (-(t.1 + t.2)) * (endValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 4 2 (by decide)) ht hs hL (end_valued ht.1 ht.2) ![5, 4, 3, 0] 1 2 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_4 : IntegrableOn (fun α => piece (only (classTable 4) 4) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 4) 4) t s =
      Real.exp (-(t.1 + t.2)) * (1 / (t.1 * t.2) * bareValue s) / s :=
  vertex_both (hT 4 3 (by decide)) ht hs hL (vertices_valued ht.1 ht.2) ![3, 4, 1, 2] 0 5
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_010212_5 : IntegrableOn (fun α => piece (only (classTable 4) 5) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 4) 5) t s =
      Real.exp (-(t.1 + t.2)) * (1 / (t.1 * t.2) * bareValue s) / s :=
  vertex_both (hT 4 4 (by decide)) ht hs hL (vertices_valued ht.1 ht.2) ![3, 4, 5, 0] 1 2
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012012_1 : IntegrableOn (fun α => piece (only (classTable 6) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 6) 1) t s =
      Real.exp (-(t.1 + t.2)) * (midValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 6 0 (by decide)) ht hs hL (mid_valued ht.1 ht.2) ![1, 2, 4, 3] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012012_2 : IntegrableOn (fun α => piece (only (classTable 6) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 6) 2) t s =
      Real.exp (-(t.1 + t.2)) * (midValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 6 1 (by decide)) ht hs hL (mid_valued ht.1 ht.2) ![4, 5, 1, 0] 2 3 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_1 : IntegrableOn (fun α => piece (only (classTable 7) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 1) t s =
      Real.exp (-(t.1 + t.2)) * (innerValue t.1 t.2 * bareValue s) / s :=
  vertex_both (hT 7 0 (by decide)) ht hs hL (inner_valued ht.1 ht.2) ![1, 2, 4, 3] 0 5 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_3 : IntegrableOn (fun α => piece (only (classTable 7) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 3) t s =
      Real.exp (-(t.1 + t.2)) * (innerValue t.2 t.1 * bareValue s) / s :=
  vertex_both (hT 7 2 (by decide)) ht hs hL (inner_valued ht.2 ht.1) ![4, 5, 1, 0] 2 3 (by decide)
    rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_5 : IntegrableOn (fun α => piece (only (classTable 7) 5) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 5) t s =
      Real.exp (-(t.1 + t.2)) * (1 / (t.1 * t.2) * bareValue s) / s :=
  vertex_both (hT 7 4 (by decide)) ht hs hL (vertices_valued ht.1 ht.2) ![2, 3, 1, 4] 0 5
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

theorem both_012021_7 : IntegrableOn (fun α => piece (only (classTable 7) 7) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 7) t s =
      Real.exp (-(t.1 + t.2)) * (1 / (t.2 * t.1) * bareValue s) / s :=
  vertex_both (hT 7 6 (by decide)) ht hs hL (vertices_valued ht.2 ht.1) ![5, 0, 4, 1] 2 3
    (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      rfl

end Terms

/-! ### The sum -/

/-- **The 17 terms are integrable over the electron parameters.** -/
theorem both_integrable (hT : TermForms) :
    GroupIntegrable bothTerms := by
  intro i k hk t ht s hs
  have hL := bareDeriv hs
  fin_cases i <;> simp only [bothTerms] at hk <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
  · rcases hk with rfl | rfl | rfl
    exacts [(both_001212_2 hT hL ht hs).1, (both_001212_4 hT hL ht hs).1,
      (both_001212_5 hT hL ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_001221_1 hT hL ht hs).1, (both_001221_3 hT hL ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_010122_2 hT hL ht hs).1, (both_010122_5 hT hL ht hs).1]
  · rcases hk with rfl | rfl | rfl | rfl
    exacts [(both_010212_1 hT hL ht hs).1, (both_010212_3 hT hL ht hs).1,
      (both_010212_4 hT hL ht hs).1, (both_010212_5 hT hL ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(both_012012_1 hT hL ht hs).1, (both_012012_2 hT hL ht hs).1]
  · rcases hk with rfl | rfl | rfl | rfl
    exacts [(both_012021_1 hT hL ht hs).1, (both_012021_3 hT hL ht hs).1,
      (both_012021_5 hT hL ht hs).1, (both_012021_7 hT hL ht hs).1]

/-- The integrals of the weights in front of the loop with the insertion. -/
theorem mark_total {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * ((∫ x in posT 3, crossedWeight a b x) + ∫ x in posT 3, crossedWeight b a x) +
      2 * ((∫ x in posT 3, nestedWeight a b x) + ∫ x in posT 3, nestedWeight b a x) -
        60 / (a * b) = -64 * (tableRatio (a / b) + 3 / 16) / (a * b) := by
  have l1 : Real.log (1 + b / a) = Real.log (1 + a / b) - Real.log (a / b) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [tableRatio_eq_massRatio (by positivity), massRatio, (crossedStatement a b ha hb).2,
    (crossedStatement b a hb ha).2, (nestedStatement a b ha hb).2, (nestedStatement b a hb ha).2,
    l1]
  field_simp
  ring

/-- **The sum of the 17 terms with an inner loop that contains both photons.** -/
theorem both_sum (hT : TermForms) (ht : t ∈ quadrant) (hs : 0 < s) :
    groupSum bothTerms t s =
      Copies.singularTwo (fun r => tableRatio r + 3 / 16) t * Copies.nonePart 1 s := by
  have hL := bareDeriv hs
  have ht' : t.swap ∈ quadrant := ⟨ht.2, ht.1⟩
  have hn := nonePart_one hs
  simp only [loopRest_mass] at hn
  change Copies.nonePart 1 s = -1 / 3 * (2 * markedValue s) / s at hn
  have hm := mark_total ht.1 ht.2
  have w1 := crossed_ward ht.1 ht.2
  have w2 := crossed_ward ht.2 ht.1
  have n1 := nested_ward ht.1 ht.2
  have n2 := nested_ward ht.2 ht.1
  change endValue t.1 t.2 + midValue t.1 t.2 + endValue t.2 t.1 = crossedWaveValue t.1 t.2 at w1
  change endValue t.2 t.1 + midValue t.2 t.1 + endValue t.1 t.2 = crossedWaveValue t.2 t.1 at w2
  change 2 * outerValue t.1 t.2 + innerValue t.1 t.2 = nestedWaveValue t.1 t.2 at n1
  change 2 * outerValue t.2 t.1 + innerValue t.2 t.1 = nestedWaveValue t.2 t.1 at n2
  rw [groupSum, Fin.sum_univ_eight]
  simp only [bothTerms, classCount, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [(both_001212_2 hT hL ht hs).2, (both_001212_4 hT hL ht hs).2, (both_001212_5 hT hL ht hs).2,
    (both_001221_1 hT hL ht hs).2, (both_001221_3 hT hL ht hs).2, (both_010122_2 hT hL ht hs).2,
    (both_010122_5 hT hL ht hs).2, (both_010212_1 hT hL ht hs).2, (both_010212_3 hT hL ht hs).2,
    (both_010212_4 hT hL ht hs).2, (both_010212_5 hT hL ht hs).2, (both_012012_1 hT hL ht hs).2,
    (both_012012_2 hT hL ht hs).2, (both_012021_1 hT hL ht hs).2, (both_012021_3 hT hL ht hs).2,
    (both_012021_5 hT hL ht hs).2, (both_012021_7 hT hL ht hs).2,
    (both_001212_2 hT hL ht' hs).2, (both_001212_4 hT hL ht' hs).2,
    (both_001212_5 hT hL ht' hs).2, (both_001221_1 hT hL ht' hs).2,
    (both_001221_3 hT hL ht' hs).2, (both_010122_2 hT hL ht' hs).2,
    (both_010122_5 hT hL ht' hs).2, (both_010212_1 hT hL ht' hs).2,
    (both_010212_3 hT hL ht' hs).2, (both_010212_4 hT hL ht' hs).2,
    (both_010212_5 hT hL ht' hs).2, (both_012012_1 hT hL ht' hs).2,
    (both_012012_2 hT hL ht' hs).2, (both_012021_1 hT hL ht' hs).2,
    (both_012021_3 hT hL ht' hs).2, (both_012021_5 hT hL ht' hs).2,
    (both_012021_7 hT hL ht' hs).2]
  simp only [Prod.fst_swap, Prod.snd_swap, ← w1, ← w2, ← n1, ← n2, hn, Copies.singularTwo]
  rw [add_comm t.2 t.1, mul_comm t.2 t.1]
  have hR : tableRatio (t.1 / t.2) + 3 / 16 = -(t.1 * t.2) / 64 *
      (2 * ((∫ x in posT 3, crossedWeight t.1 t.2 x) + ∫ x in posT 3, crossedWeight t.2 t.1 x) +
        2 * ((∫ x in posT 3, nestedWeight t.1 t.2 x) + ∫ x in posT 3, nestedWeight t.2 t.1 x) -
          60 / (t.1 * t.2)) := by
    have h1 : t.1 * t.2 ≠ 0 := (mul_pos ht.1 ht.2).ne'
    rw [hm]
    generalize t.1 * t.2 = p at h1 ⊢
    field_simp
  rw [hR]
  have h1 : t.1 * t.2 ≠ 0 := (mul_pos ht.1 ht.2).ne'
  generalize t.1 * t.2 = p at h1 ⊢
  generalize (∫ x in posT 3, crossedWeight t.1 t.2 x) = c₁
  generalize (∫ x in posT 3, crossedWeight t.2 t.1 x) = c₂
  generalize (∫ x in posT 3, nestedWeight t.1 t.2 x) = d₁
  generalize (∫ x in posT 3, nestedWeight t.2 t.1 x) = d₂
  field_simp
  push_cast
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
