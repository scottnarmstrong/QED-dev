/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Family
public import QED.FourLoop.Ends.EdgeRate
public import QED.DimReg.GaussCert.FastLabel
import QED.DimReg.ThreeLoopVal8MellinCoords
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# A bound of a label that does not converge on the mass shell

The external square is `-(1 - t)`.

* `pairOk`: a certificate in which the powers of two electrons are lowered by one half;
* `mul_le_of_half`: **`t F t` is at most the bound of the certificate** for `0 < t ≤ 1`.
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
open QED.DimReg.LineBound
open scoped ENNReal

namespace QED.FourLoop.Ends

noncomputable section

/-- Twice the powers of the lines, where the powers of the lines `i` and `j` are lowered by
`1/2`. -/
def pairHs (e : FastLab Unit) (i j : ℕ) : List ℕ :=
  e.on.map fun a => 2 * (dgt e.key a - 6) - bif Nat.beq a i || Nat.beq a j then 1 else 0

/-- The check of the certificate: `i` and `j` are two electrons of the label, and the integral with
the lowered powers is at most the number that belongs to the bound `B` of `t F t`. -/
def pairOk (P : Prob) (K k q Dd : ℕ) (e : FastLab Unit) (i j : ℕ) : Bool :=
  e.lab.lineOk P K k && e.geo P k && !(Nat.beq i j) && e.on.contains i && e.on.contains j &&
    !decide (((P.sec k).var i).u.getD P.L 0 = 0) && !decide (((P.sec k).var j).u.getD P.L 0 = 0) &&
    match allF e.on.length e.rs (fun _ => [⟨1, [], [], 0⟩]) (pairHs e i j) (2 * Dd - q) (2 * Dd + q)
      Dd 0 1 with
    | some a => Nat.ble (a * 2 ^ (e.on.map fun a => dgt e.key a - 6).sum)
        (e.B * unit * facProd e.lab * 2 ^ (2 * P.L + 2))
    | none => false

/-- The problem with `L` loop momenta, the sectors `secs` and the external square `-z`, where `z` is
the parameter. -/
private abbrev param (L : ℕ) (secs : List Sec) : Prob := ⟨L, 0, -1, secs⟩
/-- The number of the lines of the sector `k` with a positive power in the label `κ`. -/
private abbrev count (P : Prob) (k κ : ℕ) := (selected (P.sec k) κ).length
/-- The embedding of the lines with a positive power into all lines of the sector `k`. -/
private abbrev emb (P : Prob) (k κ : ℕ) := lineEmb (P.sec k) κ
/-- The powers of the lines with a positive power. -/
private abbrev powers (P : Prob) (k κ : ℕ) (j : Fin (count P k κ)) := dgt κ (emb P k κ j) - 6

variable {L m : ℕ}

/-- The determinant of the loop block. -/
private def lineDet (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (loopBlock (lineQ u x)).det

/-- The difference between the mass and the Schur complement. -/
private def gap (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  mass u x - schur (lineQ u x)

/-- The dimension-four density for a label without a numerator. -/
private def kernel (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (t : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  wgt u p x * Real.exp (-gap u x - t * schur (lineQ u x))

/-- A selected loop basis makes the determinant positive on the orthant. -/
private theorem lineDet_pos {secs : List Sec} {k : ℕ} {D : ℤ}
    {f : Fin m ↪ Fin ((param L secs).sec k).N}
    (hs : (⟨L, -1, 0, secs⟩ : Prob).Shell k 0 D)
    (hbase : ∃ q, IsBase (loopPart ((param L secs).vecs k ∘ f)) q)
    {x : Fin m → ℝ} (hx : x ∈ orth (Fin m)) :
    0 < lineDet ((param L secs).vecs k ∘ f) x := by
  rw [lineDet, ← label_form f 0 x (fun j => hs.shell.line (f j))]
  exact det_pos_zero hs hbase hx

/-- The weight of a label without a numerator is nonnegative on the orthant. -/
private theorem wgt_nonneg {u : Fin m → Fin (L + 1) → ℝ} (p : Fin m → ℕ)
    {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) (hdet : 0 < lineDet u x) : 0 ≤ wgt u p x :=
  mul_nonneg (factorial_weight p x hx).1 (Real.rpow_nonneg hdet.le _)

/-- The edge certificate uses one singleton mask for each weighted electron. -/
private def edgeCert (S : Sec) (L κ den : ℕ) (es : List (ℕ × ℕ)) : Cert :=
  ⟨den, lines S L κ den, 0, es.map fun e => (e.1, 2 ^ e.2)⟩

/-- The certificate entries in the order given by the line embedding. -/
private theorem cert_lines_edge (S : Sec) (L κ den : ℕ) (es : List (ℕ × ℕ)) :
    (edgeCert S L κ den es).ls = List.ofFn (fun j =>
      let i := lineEmb S κ j
      (⟨i, den * (dgt κ i - 6), !decide ((S.var i).u.getD L 0 = 0),
        decide ((S.var i).u.getD L 0 = 0) && !decide ((S.var i).a = 0)⟩ : Ln)) := by
  rw [edgeCert, lines, range_filter_map]
  exact (List.ofFn_getElem_eq_map (selected S κ) _).symm

/-- The finite check fixes the line digit and the squared mass. -/
private theorem checked_line_edge {S : Sec} {L R κ den : ℕ} {es : List (ℕ × ℕ)}
    (h : edgeOk S L R κ den es = true) (i : Fin S.N) :
    6 ≤ dgt κ i ∧ (S.var i).a = (S.var i).u.getD L 0 ^ 2 := by
  simp only [edgeOk, Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.1.1.1 i (List.mem_range.mpr i.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  rcases hi.2 with ⟨ha, hu⟩ | ha
  · rw [ha, hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  · simpa [pow_two] using ha

/-- The checked digits describe an integral label without a numerator. -/
private theorem integral_label_edge {P : Prob} {k R κ den : ℕ} {es : List (ℕ × ℕ)}
    (hl : edgeOk (P.sec k) P.L R κ den es = true) :
    IsLab P k (lineEmb (P.sec k) κ) (fun i => dgt κ (lineEmb (P.sec k) κ i) - 6)
      none (idx _ κ) := by
  have hpos (j : Fin (selected (P.sec k) κ).length) : 6 < dgt κ (lineEmb (P.sec k) κ j) :=
    (selected_iff _).1 ⟨j, rfl⟩
  refine ⟨fun j => ?_, fun j => ?_, by simp, fun i hline _ => ?_⟩
  · have := hpos j
    omega
  · change (dgt κ (lineEmb (P.sec k) κ j) : ℤ) - 6 =
      ((dgt κ (lineEmb (P.sec k) κ j) - 6 : ℕ) : ℤ)
    have := hpos j
    omega
  · change (dgt κ i : ℤ) - 6 = 0
    by_cases hi : (i : ℕ) < (P.sec k).N
    · obtain ⟨j, hj⟩ := (mem_range_lines (S := P.sec k)).2 hi
      have hp : ¬6 < dgt κ j := fun hp => by
        obtain ⟨a, ha⟩ := (selected_iff j).2 hp
        exact hline a (ha ▸ hj)
      have hd := (checked_line_edge hl j).1
      have hj' : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      rw [← hj']
      omega
    · have h := hl
      simp only [edgeOk, Bool.and_eq_true] at h
      have hm : (i : ℕ) - (P.sec k).N < (P.sec k).M := by have := i.isLt; omega
      have hd := List.all_eq_true.mp h.1.1.2 _ (List.mem_range.mpr hm)
      rw [Nat.beq_eq, show (P.sec k).N + ((i : ℕ) - (P.sec k).N) = i by omega] at hd
      rw [hd]
      norm_num

/-- The flags identify the heavy lines and the electrons among the selected lines. -/
private theorem line_flags_edge {P : Prob} {k R κ den : ℕ} {es : List (ℕ × ℕ)}
    (hl : edgeOk (P.sec k) P.L R κ den es = true)
    (i : Fin (selected (P.sec k) κ).length) :
    let c := edgeCert (P.sec k) P.L κ den es
    let f := lineEmb (P.sec k) κ
    ((c.ls.map (·.hv)).getD i false = true ↔
      IsHeavy (P.vecs k ∘ f) (P.masses k 0 ∘ f) i) ∧
    ((c.ls.map (·.el)).getD i false = true ↔ IsElectron (P.vecs k ∘ f) i) := by
  dsimp only
  simp only [cert_lines_edge, List.map_ofFn, getD_ofFn, IsHeavy, IsElectron, Function.comp_apply,
    Prob.vecs, Var.vec, Fin.val_last, Prob.masses_eq, mul_zero, add_zero, Bool.not_eq_true',
    decide_eq_false_iff_not, Int.cast_eq_zero]
  constructor
  · let v := (P.sec k).var (lineEmb (P.sec k) κ i)
    change (decide (v.u.getD P.L 0 = 0) && !decide (v.a = 0)) = true ↔
      v.u.getD P.L 0 = 0 ∧ 0 < (v.a : ℝ)
    have ha : v.a = v.u.getD P.L 0 ^ 2 := (checked_line_edge hl (lineEmb (P.sec k) κ i)).2
    by_cases h : v.u.getD P.L 0 = 0
    · have hv : v.a = 0 := by rw [ha, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      simp only [h, hv, decide_true, Bool.not_true, Bool.and_false, Int.cast_zero, lt_irrefl,
        and_false, Bool.false_eq_true]
    · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, false_and]
  · simp only [ne_eq, Int.cast_eq_zero]

/-- A circuit in the certificate selects an electron of positive power. -/
private theorem checked_electron {P : Prob} {k R κ den : ℕ} {es : List (ℕ × ℕ)}
    (hl : edgeOk (P.sec k) P.L R κ den es = true)
    {e : ℕ × ℕ} (he : e ∈ es) :
    ∃ i, (lineEmb (P.sec k) κ i : ℕ) = e.2 ∧
      IsElectron (P.vecs k ∘ lineEmb (P.sec k) κ) i := by
  simp only [edgeOk, Bool.and_eq_true] at hl
  have h := List.all_eq_true.mp hl.1.2 e he
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  let j : Fin (P.sec k).N := ⟨e.2, h.1.1⟩
  obtain ⟨i, hi⟩ := (selected_iff j).2 h.1.2
  refine ⟨i, congrArg Fin.val hi, ?_⟩
  simpa [IsElectron, Function.comp_apply, hi, Prob.vecs, Var.vec, j] using h.2

/-- The power certificate supplies convergence conditions for all its valid choices. -/
private theorem checked_conv_edge {P : Prob} {k R κ den : ℕ} {es : List (ℕ × ℕ)}
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hl : edgeOk (P.sec k) P.L R κ den es = true)
    (hc : (edgeCert (P.sec k) P.L κ den es).ok P.L R = true) :
    let c := edgeCert (P.sec k) P.L κ den es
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
      rw [cert_lines_edge, List.map_ofFn]
      rfl)
    (fun i => (line_flags_edge hl i).1) (fun i => (line_flags_edge hl i).2) g a hg ha
  exact ⟨h.1, h.2⟩

/-- The normalized total weight of the electron reductions. -/
private def edgeWeight (den : ℕ) (es : List (ℕ × ℕ)) : ℝ :=
  ((es.map Prod.fst).sum : ℝ) / den

/-- An electron's nonzero integral external component has square at least one. -/
private theorem electron_sq_ge_one {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {i : Fin m} (he : IsElectron (P.vecs k ∘ f) i) :
    1 ≤ ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
  let a := ((P.sec k).var (f i)).u.getD P.L 0
  have ha : (a : ℝ) ≠ 0 := he
  have haz : a ≠ 0 := Int.cast_ne_zero.mp ha
  have hsq : 1 ≤ a ^ 2 :=
    Int.add_one_le_iff.mpr (lt_of_le_of_ne (sq_nonneg a) (pow_ne_zero 2 haz).symm)
  change (1 : ℝ) ≤ (a : ℝ) ^ 2
  exact_mod_cast hsq

/-- The mass is at least the parameter of a line with nonzero integral external component. -/
private theorem electron_le_mass {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) {i : Fin m}
    (he : IsElectron (P.vecs k ∘ f) i) : x i ≤ mass (P.vecs k ∘ f) x := by
  calc
    x i ≤ ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 * x i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (electron_sq_ge_one he) (hx i).le
    _ ≤ mass (P.vecs k ∘ f) x :=
      single_le_sum (f := fun j => ((P.vecs k ∘ f) j (Fin.last P.L)) ^ 2 * x j)
        (fun j _ => mul_nonneg (sq_nonneg _) (hx j).le) (mem_univ i)

/-- Each singleton inverse sum is bounded below using its selected parameter. -/
private theorem inv_le_invSum {m N s : ℕ} {f : Fin m ↪ Fin N} {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) {i : Fin m} (hi : s.testBit (f i) = true) :
    (x i)⁻¹ ≤ invSum f s x := by
  unfold invSum
  calc
    (x i)⁻¹ = (if s.testBit (f i) = true then (x i)⁻¹ else 0) := by simp only [hi, ite_true]
    _ ≤ _ := single_le_sum (f := fun j => if s.testBit (f j) = true then (x j)⁻¹ else 0)
      (fun j _ => by
        split_ifs
        · exact (inv_pos.mpr (hx j)).le
        · exact le_rfl) (mem_univ i)

/-- Multiplying the inverse-sum bounds gives the power of the total weight. -/
private theorem mass_pow_le_circ {m N den : ℕ} {f : Fin m ↪ Fin N} {x : Fin m → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, 0 < x i) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, ∃ i, (f i : ℕ) = e.2 ∧ x i ≤ M) :
    (1 + M) ^ (-edgeWeight den es) ≤ circ f den (es.map fun e => (e.1, 2 ^ e.2)) x := by
  have hbase : 0 < 1 + M := by linarith
  induction es with
  | nil => simp [edgeWeight, circ]
  | cons e es ih =>
    obtain ⟨i, hi, hxM⟩ := he e List.mem_cons_self
    have hinv := inv_le_invSum hx (f := f) (s := 2 ^ e.2) (i := i) (by
      rw [Nat.testBit_two_pow, hi]
      simp)
    have hpow : (1 + M) ^ (-((e.1 : ℝ) / den)) ≤
        invSum f (2 ^ e.2) x ^ ((e.1 : ℝ) / den) := by
      rw [Real.rpow_neg hbase.le, ← Real.inv_rpow hbase.le]
      exact Real.rpow_le_rpow (by positivity)
        ((inv_anti₀ (hx i) (hxM.trans (by linarith))).trans hinv) (by positivity)
    have htail := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    have hw : -edgeWeight den (e :: es) = -((e.1 : ℝ) / den) - edgeWeight den es := by
      simp only [edgeWeight, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      ring
    rw [hw, sub_eq_add_neg, Real.rpow_add hbase]
    exact mul_le_mul hpow htail (Real.rpow_nonneg hbase.le _)
      (Real.rpow_nonneg ((inv_pos.mpr (hx i)).le.trans hinv) _)

/-- Any positive decay absorbs a fixed inverse power of one plus the mass. -/
private theorem exp_mass_bound (w : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M ≥ 0,
      Real.exp (-(r * M)) ≤ C * (1 + M) ^ (-w) := by
  obtain ⟨n, hn⟩ := exists_nat_ge w
  refine ⟨(n.factorial : ℝ) * Real.exp r / r ^ n, by positivity, fun M hM => ?_⟩
  have hb : 0 < 1 + M := by positivity
  rw [Real.rpow_neg hb.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hb w)]
  have hp : (1 + M) ^ w ≤ (1 + M) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hM) hn
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)).trans ?_
  apply (le_div_iff₀ (pow_pos hr n)).mpr
  have he := Real.pow_div_factorial_le_exp (r * (1 + M)) (by positivity) n
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)] at he
  calc
    _ = Real.exp (-(r * M)) * (r * (1 + M)) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp (-(r * M)) * (Real.exp (r * (1 + M)) * n.factorial) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add, show -(r * M) + r * (1 + M) = r by ring, mul_comm]

/-- Half the gap can be retained while gaining exponential decay in the full mass. -/
private theorem exp_split {S R r : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hr₁ : r ≤ 1) :
    Real.exp (-S - r * R) ≤ Real.exp (-(1 / 2 * S)) * Real.exp (-(r * (S + R) / 2)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) hS, mul_nonneg hr hR]

/-- The weight at general dimension has the same factorial normalization. -/
private def dimWeight (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (d : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  (∏ j, x j ^ (p j - 1) * ((p j - 1).factorial : ℝ)⁻¹) * lineDet u x ^ (-(d / 2))

/-- The dimension-dependent density still has an affine exponent in the parameter. -/
private theorem plain_density {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    (p : Fin m → ℕ) (d z : ℝ) (x : Fin m → ℝ) (hsq : P.sq z = -z)
    (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hb : ∀ i, ((P.sec k).var (f i)).b = 0)
    (ha : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    let u := P.vecs k ∘ f
    labDens P k f p none d z x =
      dimWeight u p d x * Real.exp (-gap u x - (1 - z) * schur (lineQ u x)) := by
  have hm : ∑ j, ext P k f x j * ((P.sec k).form P.L z).m j = mass (P.vecs k ∘ f) x := by
    rw [QED.FourLoop.Ends.ext, sum_extend_mul, mass]
    refine sum_congr rfl fun i _ => ?_
    change x i * P.masses k z (f i) = _
    rw [line_constant z i (hb i) (ha i), mul_comm]
  let u := P.vecs k ∘ f
  let R := schur (lineQ u x)
  have hexp : -mass u x - (-z) * R = -(mass u x - R) - (1 - z) * R := by ring
  dsimp only
  rw [labDens, numFac, one_mul, gauss, label_form f z x hl, hm, hsq, neg_div, dimWeight,
    lineDet, gap, mul_assoc, hexp]

/-- On positive parameters a circuit majorant controls the dimension-dependent kernel. -/
private theorem edge_kernel_le {N den : ℕ} {f : Fin m ↪ Fin N}
    {u : Fin m → Fin (L + 1) → ℝ} {p : Fin m → ℕ} {x : Fin m → ℝ}
    {es : List (ℕ × ℕ)} {C H d z r : ℝ} (hx : ∀ j, 0 < x j) (hdet : 0 < lineDet u x)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hz : r ≤ 1 - z) (hC : 0 ≤ C)
    (hdec : Real.exp (-(r / 2 * mass u x)) ≤ C * (1 + mass u x) ^ (-edgeWeight den es))
    (he : ∀ e ∈ es, ∃ j, (f j : ℕ) = e.2 ∧ x j ≤ mass u x)
    (hH : (∏ j, x j ^ (p j - 1)) * lineDet u x ^ (-(d / 2)) * (1 + 1) *
      circ f den (es.map fun e => (e.1, 2 ^ e.2)) x * Real.exp (-(1 / 2 * gap u x)) ≤ H) :
    |dimWeight u p d x * Real.exp (-gap u x - (1 - z) * schur (lineQ u x))| ≤ C * H := by
  let R := schur (lineQ u x)
  let S := gap u x
  let M := mass u x
  let W := dimWeight u p d x
  let A := (∏ j, x j ^ (p j - 1)) * lineDet u x ^ (-(d / 2))
  let B := circ f den (es.map fun e => (e.1, 2 ^ e.2)) x
  have hgeom := line_geometry hx hdet
  have hR : 0 ≤ R := hgeom.2.1
  have hS : 0 ≤ S := hgeom.2.2
  have hM : 0 ≤ M := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hx j).le
  have hMR : S + R = M := sub_add_cancel _ _
  have hB := mass_pow_le_circ (den := den) hM hx es he
  have hD := Real.rpow_nonneg hdet.le (-(d / 2))
  have hW : 0 ≤ W := mul_nonneg (factorial_weight p x hx).1 hD
  have hA : 0 ≤ A := mul_nonneg (prod_nonneg fun j _ => pow_nonneg (hx j).le _) hD
  have hWA : W ≤ A * (1 + 1) :=
    (mul_le_mul_of_nonneg_right (factorial_weight p x hx).2 hD).trans
      (le_mul_of_one_le_right hA (by norm_num))
  have hE : Real.exp (-S - (1 - z) * R) ≤ Real.exp (-(1 / 2 * S)) * (C * B) := by
    have hs := exp_split hS hR hr hr₁
    rw [hMR, show r * M / 2 = r / 2 * M by ring] at hs
    exact (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hz hR) _)).trans
      (hs.trans (mul_le_mul_of_nonneg_left
        (hdec.trans (mul_le_mul_of_nonneg_left hB hC)) (Real.exp_nonneg _)))
  change |W * Real.exp (-S - (1 - z) * R)| ≤ C * H
  rw [abs_of_nonneg (mul_nonneg hW (Real.exp_nonneg _))]
  calc
    _ ≤ (A * (1 + 1)) * (Real.exp (-(1 / 2 * S)) * (C * B)) :=
      mul_le_mul hWA hE (Real.exp_nonneg _) (mul_nonneg hA (by norm_num))
    _ = C * (A * (1 + 1) * B * Real.exp (-(1 / 2 * S))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hH hC

/-- A positive lower bound on the distance from the shell holds in a product neighborhood. -/
private theorem eventually_near {δ t r : ℝ} (hδ : 0 < δ) (hrt : r < t) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
      |q.1 - 4| ≤ δ ∧ r ≤ 1 - q.2 := by
  have hd : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| < δ := by
    filter_upwards [Metric.ball_mem_nhds (4 : ℝ) hδ] with d hd
    simpa only [Metric.mem_ball, Real.dist_eq] using hd
  have hz : ∀ᶠ z : ℝ in 𝓝[Set.Iic 1] (1 - t), z < 1 - r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  exact (hd.prod_mk hz).mono fun q hq => ⟨hq.1.le, by linarith [hq.2]⟩

/-- The edge check identifies the limit with the integral at every positive parameter. -/
private theorem edge_limit {secs : List Sec} {k K κ R den : ℕ} {D : ℤ}
    {es : List (ℕ × ℕ)} (fam : Fam L secs k K D R κ)
    (hl : edgeOk ((param L secs).sec k) L R κ den es = true) :
    let P := param L secs
    ∀ t, 0 < t →
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ)),
        labDens P k (emb P k κ) (powers P k κ) none 4 (1 - s) x) t := by
  intro P
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let f := emb P k κ
  let p := powers P k κ
  let u := P.vecs k ∘ f
  let c := edgeCert (P.sec k) L κ den es
  have hc : c.ok L R = true := by
    simp only [edgeOk, Bool.and_eq_true] at hl
    exact hl.2
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have he (a : ℕ × ℕ) (ha : a ∈ es) : ∃ j, (f j : ℕ) = a.2 ∧ IsElectron u j :=
    checked_electron hl ha
  have hm : ∀ a ∈ c.cs, ∃ j, a.2.testBit (f j) = true := by
    intro a ha
    change a ∈ es.map (fun b => (b.1, 2 ^ b.2)) at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, _⟩ := he b hb
    exact ⟨j, by simp only [Nat.testBit_two_pow, hj, decide_true]⟩
  have hconv := checked_conv_edge (P := P₀) fam.rank hl hc
  have hbase := base_of_choices (P := P₀) hm hconv
  have hdet (x) (hx : x ∈ orth (Fin (count P k κ))) : 0 < lineDet u x :=
    lineDet_pos fam.shell hbase hx
  have hb (j : Fin (P.sec k).N) : ((P.sec k).var j).b = 0 := fam.b ((P.sec k).lines j)
  have ha (j) : ((P.sec k).var (f j)).a = ((P.sec k).var (f j)).u.getD L 0 ^ 2 :=
    (checked_line_edge hl (f j)).2
  have hp (j : Fin (count P k κ)) : (c.ls.map (·.nu)).getD j 0 = c.den * p j := by
    dsimp only [c]
    rw [cert_lines_edge, List.map_ofFn, getD_ofFn]
    rfl
  have hil : IsLab P k f p none (idx _ κ) := integral_label_edge hl
  obtain ⟨δ, hδ, g, hg, hbound⟩ := exists_common_bound P₀ k _ D f p c (1 / 2) (by norm_num)
    fam.shell hb hden hil.one_le hp hm hconv
  intro t ht
  let r := min (t / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  have hrt : r < t := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C, hC, hdec⟩ := exp_mass_bound (edgeWeight den es) (show 0 < r / 2 by positivity)
  have hdom : ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
      ∀ x ∈ orth (Fin (count P k κ)), |labDens P k f p none q.1 q.2 x| ≤ C * g x := by
    filter_upwards [eventually_near hδ hrt] with q hq x hx
    have hx' := mem_orth.mp hx
    have hM : 0 ≤ mass u x := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hx' j).le
    have hxe (a : ℕ × ℕ) (ha : a ∈ es) : ∃ j, (f j : ℕ) = a.2 ∧ x j ≤ mass u x := by
      obtain ⟨j, hj, hEl⟩ := he a ha
      exact ⟨j, hj, electron_le_mass hx' hEl⟩
    have hmass : ∑ j, P.masses k 0 (f j) * x j = mass u x :=
      sum_congr rfl fun j _ => by rw [line_constant (P := P) (f := f) 0 j (hb (f j)) (ha j)]
    have hmajor := hbound q.1 hq.1 x hx
    simp only [c, edgeCert, Nat.cast_zero, zero_div, Real.rpow_zero] at hmajor
    change (∏ j, x j ^ (p j - 1)) * lineDet u x ^ (-(q.1 / 2)) * (1 + 1) *
      circ f den (es.map fun a => (a.1, 2 ^ a.2)) x *
      Real.exp (-(1 / 2 * ((∑ j, P.masses k 0 (f j) * x j) - schur (lineQ u x)))) ≤ g x
      at hmajor
    rw [hmass] at hmajor
    change |labDens P k f p none q.1 q.2 x| ≤ _
    rw [plain_density (P := P) (f := f) p q.1 q.2 x (by norm_num [P, param, Prob.sq])
      (fun j => fam.shell.shell.line (f j)) (fun j => hb (f j)) ha]
    exact edge_kernel_le hx' (hdet x hx) hr.le (min_le_right _ _) hq.2 hC (hdec _ hM) hxe hmajor
  have h := tendsto_val P k _ f p none (idx _ κ) (Set.Iic 1) (1 - t) (fun x => C * g x)
    toFour hil (sub_le_self _ ht.le) (fun d z hi _ hz => fam.fine d z hi hz)
    hbase (hg.const_mul C) hdom inferInstance nhdsWithin_le_nhds toFour_irr
  simpa only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from fam.hK) fam.hk] using h.2

/-- The positive powers determine the range of the line embedding. -/
private theorem line_range_iff {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))} {n : _ → ℤ}
    (h : IsLab P k f p b n) (j : Fin (P.sec k).N) :
    j ∈ Set.range f ↔ 0 < n ((P.sec k).lines j) := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [h.line]
    exact_mod_cast (h.one_le i)
  · intro hp
    by_contra hout
    have hb : b ≠ some ((P.sec k).lines j) := fun hb => by
      have hn := (h.num _ hb).1
      omega
    have hz := h.off ((P.sec k).lines j)
      (fun i hi => hout ⟨i, (P.sec k).lines.injective hi⟩) hb
    omega

/-- Relabeling the positive powers is a volume-preserving permutation of the coordinates. -/
private theorem integral_reindex {P : Prob} {k m m' : ℕ}
    {f : Fin m ↪ Fin (P.sec k).N} {g : Fin m' ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {p' : Fin m' → ℕ} {b : Option (Fin ((P.sec k).N + (P.sec k).M))}
    {n : _ → ℤ} (hf : IsLab P k f p b n) (hg : IsLab P k g p' b n) (d z : ℝ) :
    (∫ x in orth (Fin m), labDens P k f p b d z x) =
      ∫ x in orth (Fin m'), labDens P k g p' b d z x := by
  have hrange : Set.range g = Set.range f := Set.ext fun j =>
    (line_range_iff hg j).trans (line_range_iff hf j).symm
  let σ : Fin m' ≃ Fin m := (Equiv.ofInjective g g.injective).trans
    ((Set.equivOfEq hrange).trans (Equiv.ofInjective f f.injective).symm)
  have hσ (i : Fin m') : f (σ i) = g i := by
    exact congrArg Subtype.val ((Equiv.ofInjective f f.injective).apply_symm_apply _)
  have hp (i : Fin m') : p (σ i) = p' i := by
    have he := hf.line (σ i)
    rw [hσ, hg.line] at he
    exact_mod_cast he.symm
  have hemb : g.trans (P.sec k).lines = σ.toEmbedding.trans (f.trans (P.sec k).lines) := by
    apply Function.Embedding.ext
    intro i
    exact congrArg (P.sec k).lines (hσ i).symm
  let E := MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl ℝ)
  have hpre : E ⁻¹' orth (Fin m) = orth (Fin m') := by
    ext x
    change x ∘ σ.symm ∈ orth (Fin m) ↔ x ∈ orth (Fin m')
    simp only [mem_orth, Function.comp_apply]
    exact ⟨fun hx i => by simpa using hx (σ i), fun hx i => hx (σ.symm i)⟩
  have hE : MeasurePreserving E volume volume :=
    volume_preserving_arrowCongr' σ (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hchange := hE.setIntegral_preimage_emb E.measurableEmbedding
    (labDens P k f p b d z) (orth (Fin m))
  rw [← hchange, hpre]
  apply setIntegral_congr_fun measurableSet_orth
  intro x _
  change labDens P k f p b d z (x ∘ σ.symm) = labDens P k g p' b d z x
  have hext : ext P k f (x ∘ σ.symm) = ext P k g x := by
    unfold QED.FourLoop.Ends.ext
    rw [hemb, mellinZeroExtend_reindex]
  rw [labDens, labDens, hext]
  congr 1
  rw [← σ.prod_comp (fun i => (x ∘ σ.symm) i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hp]

/-- A nonnegative endpoint has a nontrivial limit filter. -/
private theorem limit_eq_integral {P : Prob} {K k m κ : ℕ} {F : ℝ → ℝ} {t : ℝ}
    {f : Fin m ↪ Fin (P.sec k).N} {p : Fin m → ℕ}
    {b : Option (Fin ((P.sec k).N + (P.sec k).M))} (ht : 0 ≤ t) (hF : IsLim P K κ F t)
    (h : IsLim P K κ (fun u => ∫ x in orth (Fin m), labDens P k f p b 4 (1 - u) x) t) :
    F t = ∫ x in orth (Fin m), labDens P k f p b 4 (1 - t) x := by
  have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot :=
    nhdsWithin_neBot_of_mem (sub_le_self _ ht : 1 - t ∈ Set.Iic (1 : ℝ))
  exact Complex.ofReal_injective (tendsto_nhds_unique hF h)

/-- The Schur complement is homogeneous under positive scaling. -/
private theorem schur_smul {L : ℕ} (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    {s : ℝ} (hs : 0 < s) (hU : IsUnit (loopBlock Q).det) :
    schur (s • Q) = s * schur Q := by
  let : Invertible s := invertibleOfNonzero hs.ne'
  have hB : loopBlock (s • Q) = s • loopBlock Q := rfl
  have hv : (fun i : Fin L => (s • Q) i.castSucc (Fin.last L)) =
      s • (fun i : Fin L => Q i.castSucc (Fin.last L)) := rfl
  rw [schur, schur, hB, hv, Matrix.inv_smul _ _ hU, smul_mulVec, mulVec_smul,
    smul_smul, invOf_mul_self, one_smul, smul_dotProduct]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_sub]

/-- The line quadratic form scales with its parameters. -/
private theorem lineQ_smul (u : Fin m → Fin (L + 1) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    lineQ u (s • x) = s • lineQ u x := by
  simp only [lineQ, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The loop determinant has degree equal to the number of loops. -/
private theorem lineDet_smul (u : Fin m → Fin (L + 1) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    lineDet u (s • x) = s ^ L * lineDet u x := by
  rw [lineDet, lineQ_smul, show loopBlock (s • lineQ u x) = s • loopBlock (lineQ u x) from rfl,
    Matrix.det_smul, Fintype.card_fin, lineDet]

/-- The gap scales linearly where the loop block is invertible. -/
private theorem gap_smul (u : Fin m → Fin (L + 1) → ℝ) {s : ℝ} (hs : 0 < s)
    {x : Fin m → ℝ} (hdet : 0 < lineDet u x) : gap u (s • x) = s * gap u x := by
  have hU : IsUnit (loopBlock (lineQ u x)).det := isUnit_iff_ne_zero.mpr hdet.ne'
  rw [gap, gap, lineQ_smul, schur_smul _ hs hU, mul_sub]
  congr 1
  simp only [mass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm s]

/-- The factorial weight and determinant give the factor for doubling the parameters. -/
private theorem wgt_two (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ)
    {x : Fin m → ℝ} (hdet : 0 < lineDet u x) :
    wgt u p ((2 : ℝ) • x) = (2 ^ (∑ j, (p j - 1)) / 2 ^ (2 * L)) * wgt u p x := by
  have hp : (∏ j, ((2 : ℝ) • x) j ^ (p j - 1) * ((p j - 1).factorial : ℝ)⁻¹) =
      (2 : ℝ) ^ (∑ j, (p j - 1)) *
        (∏ j, x j ^ (p j - 1) * ((p j - 1).factorial : ℝ)⁻¹) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
  have hd : ((2 : ℝ) ^ L) ^ (-2 : ℝ) = ((2 : ℝ) ^ (2 * L))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, Nat.mul_comm L 2]
  change _ * lineDet u ((2 : ℝ) • x) ^ (-2 : ℝ) =
    _ * (_ * lineDet u x ^ (-2 : ℝ))
  rw [hp, lineDet_smul, Real.mul_rpow (by positivity) hdet.le, hd, div_eq_mul_inv]
  ring

/-- A positive dilation maps the orthant into itself in both directions. -/
private theorem smul_mem_orth {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    s • x ∈ orth (Fin m) ↔ x ∈ orth (Fin m) := by
  simp only [mem_orth, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]

/-- The factor from raising a power is absorbed by the mass exponential. -/
private theorem mul_exp_neg_half_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-(y / 2)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  have h₁ : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have h₂ : y / 2 ≤ Real.exp (y / 2 - 1) := by linarith only [Real.add_one_le_exp (y / 2 - 1)]
  calc
    y = 2 * (y / 2) := by ring
    _ ≤ Real.exp 1 * Real.exp (y / 2 - 1) :=
      mul_le_mul h₁ h₂ (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, show 1 + (y / 2 - 1) = y / 2 by ring]

/-- A nonnegative majorant bounds the absolute value of the integral over the orthant. -/
private theorem abs_integral_le_bound {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hp : ∀ x ∈ orth (Fin m), |f x| ≤ C * g x)
    (hg : (∫⁻ x in orth (Fin m), ENNReal.ofReal (g x)) ≤ ENNReal.ofReal B) :
    |∫ x in orth (Fin m), f x| ≤ C * B := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hB)).mp
  calc
    ENNReal.ofReal |∫ x in orth (Fin m), f x| ≤
        ∫⁻ x in orth (Fin m), ENNReal.ofReal |f x| := by
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := volume.restrict (orth (Fin m))) f)
    _ ≤ ∫⁻ x in orth (Fin m), ENNReal.ofReal (C * g x) :=
      setLIntegral_mono' measurableSet_orth fun x hx => ENNReal.ofReal_le_ofReal (hp x hx)
    _ = ENNReal.ofReal C * ∫⁻ x in orth (Fin m), ENNReal.ofReal (g x) := by
      simp only [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * B) := by
      rw [ENNReal.ofReal_mul hC]
      gcongr

/-- The powers read in the order of the fast certificate. -/
private def fastPower (e : FastLab Unit) (i : Fin e.on.length) : ℕ := dgt e.key e.on[i.val] - 6

/-- The total power before lowering the two selected electron powers. -/
private def totalPower (e : FastLab Unit) : ℕ :=
  (e.on.map fun i => dgt e.key i - 6).sum

/-- A label without numerators has the constant polynomial (1). -/
private def pairTerms (_ : Unit) : List NumTerm := [⟨1, [], [], 0⟩]

/-- The regional bound for the density with the two half-power reductions. -/
private def pairSum (e : FastLab Unit) (i j q Dd : ℕ) : Option ℕ :=
  allF e.on.length e.rs pairTerms (pairHs e i j) (2 * Dd - q) (2 * Dd + q) Dd 0 1

/-- A successful check gives the rounded integral bound and the comparison with the label bound. -/
private theorem pair_sum_checked {P : Prob} {K k q Dd : ℕ} {e : FastLab Unit} {i j : ℕ}
    (h : pairOk P K k q Dd e i j = true) :
    e.lab.lineOk P K k = true ∧ e.geo P k = true ∧ i ≠ j ∧ i ∈ e.on ∧ j ∈ e.on ∧
      ((P.sec k).var i).u.getD P.L 0 ≠ 0 ∧ ((P.sec k).var j).u.getD P.L 0 ≠ 0 ∧
      ∃ a, pairSum e i j q Dd = some a ∧
        a * 2 ^ totalPower e ≤ e.B * unit * facProd e.lab * 2 ^ (2 * P.L + 2) := by
  simp only [pairOk, Bool.and_eq_true, and_assoc, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hline, hgeo, hij, hi, hj, hei, hej, hsum⟩ := h
  refine ⟨hline, hgeo, Nat.ne_of_beq_eq_false hij,
    List.contains_iff_mem.mp hi, List.contains_iff_mem.mp hj, hei, hej, ?_⟩
  change (match pairSum e i j q Dd with
    | some a => Nat.ble (a * 2 ^ totalPower e)
        (e.B * unit * facProd e.lab * 2 ^ (2 * P.L + 2))
    | none => false) = true at hsum
  split at hsum
  · next a ha => exact ⟨a, ha, Nat.le_of_ble_eq_true hsum⟩
  · contradiction

/-- The fast line check recovers the packed label in the certificate's coordinate order. -/
private theorem fast_isLab {P : Prob} {K k : ℕ} {e : FastLab Unit}
    (hK : (P.sec k).K = K) (hline : e.lab.lineOk P K k = true) :
    ∃ f : Fin e.on.length ↪ Fin (P.sec k).N, (∀ a, (f a : ℕ) = e.on[a.val]) ∧
      IsLab P k f (fastPower e) none (idx _ e.key) := by
  simp only [LabCert.lineOk, FastLab.lab, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, List.mem_range] at hline
  obtain ⟨_, hinc, hon, hoff⟩ := hline
  have hget (a : Fin e.on.length) := hon _ (List.getElem_mem a.isLt)
  let f : Fin e.on.length ↪ Fin (P.sec k).N :=
    ⟨fun a => ⟨e.on[a], Nat.le_of_ble_eq_true (hget a).1⟩, fun a b hab =>
      Fin.ext ((incr_sound hinc).getElem_inj_iff.1 (congrArg Fin.val hab))⟩
  have hdigit (a : Fin e.on.length) : 7 ≤ dgt e.key (f a) :=
    Nat.le_of_ble_eq_true (hget a).2.1
  have hpower (a : Fin e.on.length) : fastPower e a = dgt e.key (f a) - 6 := rfl
  refine ⟨f, fun _ => rfl, ⟨fun a => ?_, fun a => ?_, by simp, fun l hl _ => ?_⟩⟩
  · rw [hpower]
    have := hdigit a
    omega
  · change (dgt e.key (f a) : ℤ) - 6 = (fastPower e a : ℤ)
    rw [hpower]
    have := hdigit a
    omega
  · rcases hoff l (hK ▸ l.isLt) with hzero | hmem
    · simp [idx, Nat.eq_of_beq_eq_true hzero]
    · obtain ⟨a, ha, heq⟩ := List.getElem_of_mem (RegCert.any_beq hmem)
      exact (hl ⟨a, ha⟩ (Fin.ext heq)).elim

/-- Every checked electron occupies a coordinate of the fast line list. -/
private theorem fast_electron {P : Prob} {k : ℕ} {e : FastLab Unit}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ a, (f a : ℕ) = e.on[a.val])
    {i : ℕ} (hi : i ∈ e.on) (he : ((P.sec k).var i).u.getD P.L 0 ≠ 0) :
    ∃ a, (f a : ℕ) = i ∧ IsElectron (P.vecs k ∘ f) a := by
  obtain ⟨a, ha, hia⟩ := List.getElem_of_mem hi
  have h : (f ⟨a, ha⟩ : ℕ) = i := (hf ⟨a, ha⟩).trans hia
  refine ⟨⟨a, ha⟩, h, ?_⟩
  simpa [IsElectron, Function.comp_apply, Prob.vecs, Var.vec, h] using he

/-- Both coordinate descriptions use the same quadratic form. -/
private theorem lineQ_eq_fast {P : Prob} {k : ℕ} {e : FastLab Unit}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ a, (f a : ℕ) = e.on[a.val])
    (x : Fin e.on.length → ℝ) :
    lineQ (P.vecs k ∘ f) x = lineSum P.L e.on.length (e.num.V P k) x := by
  have hvec (a : Fin e.on.length) : (P.vecs k ∘ f) a = lineVec P.L _ (e.num.V P k) a := by
    funext j
    have ha : (a : ℕ) < (e.num.V P k).length := by simp [NumLab.V, FastLab.num]
    rw [lineVec, List.getD_eq_getElem _ _ ha]
    simp only [NumLab.V, FastLab.num, List.getElem_map, Function.comp_apply, Prob.vecs, Var.vec, hf]
  simp only [lineQ, lineSum, hvec]

/-- The verified geometry supplies a positive determinant on the orthant. -/
private theorem fast_det_pos {P : Prob} {k : ℕ} {e : FastLab Unit}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ a, (f a : ℕ) = e.on[a.val])
    (hgeo : e.geo P k = true) {x : Fin e.on.length → ℝ} (hx : ∀ a, 0 < x a) :
    0 < lineDet (P.vecs k ∘ f) x := by
  rw [lineDet, lineQ_eq_fast hf x]
  exact det_pos_of_base (exists_base_of_geoF hgeo) hx

/-- The fractional shell density specified by the certificate at dimension four. -/
private def pairDensity (P : Prob) (k : ℕ) (e : FastLab Unit) (i j : ℕ) :
    (Fin e.on.length → ℝ) → ℝ :=
  GaussCert.dens P.L e.on.length (e.num.V P k) (e.num.bk P k)
    (fun a => (pairHs e i j).getD a 0) 1 2 1

/-- The regional certificate bounds the full integral of the fractional shell density. -/
private theorem pair_integral_le {P : Prob} {k q Dd a : ℕ} {e : FastLab Unit} {i j : ℕ}
    (hgeo : e.geo P k = true) (hDd : 0 < Dd) (hsum : pairSum e i j q Dd = some a) :
    (∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (pairDensity P k e i j x)) ≤
      ENNReal.ofReal (ofUnit a) := by
  have hdim : ((2 * Dd : ℕ) : ℝ) / Dd = 2 := by
    have hDd' : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
    push_cast
    field_simp
  have h := lintegral_allF_le (D := 2 * Dd) hgeo (by simp [pairHs]) (by decide : 0 < (1 : ℕ))
    hDd (Nat.sub_le _ _) (Nat.le_add_right _ _) hsum (G := fun _ => (1 : ℝ))
    (fun _ _ x _ => by rw [pairTerms, lval_const, Nat.cast_one, abs_one]) (t := 1) le_rfl
  simpa only [pairDensity, hdim, abs_one, one_mul, Real.one_rpow, mul_one] using h

/-- The fast certificate records the product of the original factorials. -/
private theorem fast_factorials (e : FastLab Unit) :
    (∏ a : Fin e.on.length, ((fastPower e a - 1).factorial : ℝ)) = (facProd e.lab : ℝ) := by
  have h (a : Fin e.on.length) :
      (fastPower e a - 1).factorial = (dgt e.key e.on[a.val] - 7).factorial := by
    simp only [fastPower, Nat.sub_sub, Nat.reduceAdd]
  simp only [h, ← Nat.cast_prod, facProd, FastLab.lab]
  exact congrArg (fun n : ℕ => (n : ℝ))
    (Fin.prod_univ_fun_getElem e.on (fun i => (dgt e.key i - 7).factorial))

/-- The product of the factorials is positive. -/
private theorem fast_factorials_pos (e : FastLab Unit) : (0 : ℝ) < facProd e.lab := by
  rw [← fast_factorials]
  exact prod_pos fun _ _ => by positivity

/-- The sum of the fast powers is the sum in the arithmetic check. -/
private theorem fast_powers_sum (e : FastLab Unit) :
    (∑ a : Fin e.on.length, fastPower e a) = totalPower e := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map e.on (fun i => dgt e.key i - 6))

/-- The fast density uses the same gap when the line masses have no parameter term. -/
private theorem fast_exponent {P : Prob} {k : ℕ} {e : FastLab Unit}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ a, (f a : ℕ) = e.on[a.val])
    (hb : ∀ a, ((P.sec k).var (f a)).b = 0) (x : Fin e.on.length → ℝ) :
    (∑ a ∈ (elec e.on.length (e.num.bk P k))ᶜ,
        (if (e.num.bk P k).getD a 0 = 0 then (1 : ℝ) else 0) * x a) +
      1 * shellExp (lineSum P.L e.on.length (e.num.V P k) x) = gap (P.vecs k ∘ f) x := by
  let u := P.vecs k ∘ f
  have hmass : lineQ u x (Fin.last P.L) (Fin.last P.L) = mass u x := by
    simp only [lineQ, mass, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      pow_two]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hbk (a : Fin e.on.length) : (e.num.bk P k).getD a 0 ≠ 0 := by
    have ha : (a : ℕ) < (e.num.bk P k).length := by simp [NumLab.bk, FastLab.num]
    rw [List.getD_eq_getElem _ _ ha]
    simp only [NumLab.bk, FastLab.num, List.getElem_map, ← hf a]
    by_cases he : ((P.sec k).var (f a)).u.getD P.L 0 = 0 <;>
      simp [Var.bk, isZ_eq, he, hb a, -List.getD_eq_getElem?_getD]
  have hsum : (∑ a ∈ (elec e.on.length (e.num.bk P k))ᶜ,
      (if (e.num.bk P k).getD a 0 = 0 then (1 : ℝ) else 0) * x a) = 0 :=
    sum_eq_zero fun a _ => by rw [ite_eq_right (hbk a), zero_mul]
  rw [hsum, zero_add, one_mul, ← lineQ_eq_fast hf x, shellExp, hmass, gap]

/-- Lowering a positive power by one half introduces the reciprocal square root. -/
private theorem lowered_power {p : ℕ} {x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (d : Bool) :
    x ^ (((2 * p - (if d then 1 else 0) : ℕ) : ℝ) / 2 - 1) =
      x ^ (p - 1) * (if d then (Real.sqrt x)⁻¹ else 1) := by
  cases d
  · simp only [Bool.false_eq_true, ite_false, Nat.sub_zero, mul_one]
    rw [← Real.rpow_natCast, Nat.cast_sub hp]
    congr 1
    push_cast
    ring
  · simp only [ite_true]
    rw [← Real.rpow_natCast, Nat.cast_sub hp, Nat.cast_sub (by omega : 1 ≤ 2 * p)]
    push_cast
    rw [show (2 * (p : ℝ) - 1) / 2 - 1 = ((p : ℝ) - 1) + -(1 / 2) by ring,
      Real.rpow_add hx, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-- The certificate lowers the coordinates corresponding to the two named lines. -/
private theorem pair_power {P : Prob} {k : ℕ} {e : FastLab Unit} {i j : ℕ}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ l, (f l : ℕ) = e.on[l.val])
    {a b c : Fin e.on.length} (ha : (f a : ℕ) = i) (hb : (f b : ℕ) = j)
    (hp : 1 ≤ fastPower e c) {x : ℝ} (hx : 0 < x) :
    x ^ ((((pairHs e i j).getD c 0 : ℕ) : ℝ) / 2 - 1) =
      x ^ (fastPower e c - 1) * (if c = a ∨ c = b then (Real.sqrt x)⁻¹ else 1) := by
  have heq (v : Fin e.on.length) :
      Nat.beq e.on[c.val] (f v : ℕ) = decide (c = v) := by
    apply Bool.eq_iff_iff.mpr
    rw [← hf c, Nat.beq_eq, decide_eq_true_eq]
    exact ⟨fun h => f.injective (Fin.ext h), fun h => congrArg (fun l => (f l : ℕ)) h⟩
  have hbool : (Nat.beq e.on[c.val] i || Nat.beq e.on[c.val] j) = decide (c = a ∨ c = b) := by
    rw [← ha, ← hb, heq, heq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hc : (c : ℕ) < (pairHs e i j).length := by simp [pairHs]
  rw [List.getD_eq_getElem _ _ hc]
  simp only [pairHs, List.getElem_map, hbool]
  have hpc : dgt e.key e.on[c.val] - 6 = fastPower e c := rfl
  rw [hpc]
  simpa using lowered_power hp hx (decide (c = a ∨ c = b))

/-- Two distinct reductions give precisely two inverse square root factors. -/
private theorem pair_factor {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x : Fin m → ℝ) :
    (∏ c : Fin m, if c = a ∨ c = b then (Real.sqrt (x c))⁻¹ else 1) =
      (Real.sqrt (x a) * Real.sqrt (x b))⁻¹ := by
  rw [← prod_filter]
  have hset : univ.filter (fun c : Fin m => c = a ∨ c = b) = {a, b} := by
    ext c
    simp
  rw [hset, prod_pair hab, mul_inv]

/-- The fractional density retains the original factorials and both square root factors. -/
private theorem pair_density_eq {P : Prob} {k : ℕ} {e : FastLab Unit} {i j : ℕ}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ c, (f c : ℕ) = e.on[c.val])
    {a b : Fin e.on.length} (ha : (f a : ℕ) = i) (hb : (f b : ℕ) = j) (hab : a ≠ b)
    (hp : ∀ c : Fin e.on.length, 1 ≤ fastPower e c)
    (hm : ∀ c, ((P.sec k).var (f c)).b = 0) {x : Fin e.on.length → ℝ} (hx : ∀ c, 0 < x c) :
    pairDensity P k e i j x = (facProd e.lab : ℝ) *
      (wgt (P.vecs k ∘ f) (fastPower e) x * Real.exp (-gap (P.vecs k ∘ f) x)) /
        (Real.sqrt (x a) * Real.sqrt (x b)) := by
  have hpow (c : Fin e.on.length) := pair_power hf ha hb (hp c) (hx c)
  rw [pairDensity, GaussCert.dens, ← lineSum, fast_exponent hf hm, ← lineQ_eq_fast hf x]
  simp only [hpow, wgt, prod_mul_distrib]
  rw [pair_factor hab, prod_inv_distrib, fast_factorials]
  field_simp [(fast_factorials_pos e).ne']

/-- The mass contains both selected parameters, which dominate twice their geometric mean. -/
private theorem two_sqrt_le_mass {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {x : Fin m → ℝ} (hx : ∀ c, 0 < x c) {a b : Fin m} (hab : a ≠ b)
    (ha : IsElectron (P.vecs k ∘ f) a) (hb : IsElectron (P.vecs k ∘ f) b) :
    2 * (Real.sqrt (x a) * Real.sqrt (x b)) ≤ mass (P.vecs k ∘ f) x := by
  let w (c : Fin m) := ((P.vecs k ∘ f) c (Fin.last P.L)) ^ 2 * x c
  have hw {c : Fin m} (hc : IsElectron (P.vecs k ∘ f) c) : x c ≤ w c := by
    simpa only [w, one_mul] using
      mul_le_mul_of_nonneg_right (electron_sq_ge_one hc) (hx c).le
  calc
    _ ≤ x a + x b := by
      nlinarith only [sq_nonneg (Real.sqrt (x a) - Real.sqrt (x b)),
        Real.sq_sqrt (hx a).le, Real.sq_sqrt (hx b).le]
    _ ≤ w a + w b := add_le_add (hw ha) (hw hb)
    _ = ∑ c ∈ {a, b}, w c := (sum_pair hab).symm
    _ ≤ mass (P.vecs k ∘ f) x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ =>
        mul_nonneg (sq_nonneg _) (hx c).le

/-- At doubled parameters the exponential leaves the full gap and damps the mass. -/
private theorem doubled_exp_le {u : Fin m → Fin (L + 1) → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) {x : Fin m → ℝ} (hx : ∀ c, 0 < x c)
    (hdet : 0 < lineDet u x) :
    Real.exp (-gap u ((2 : ℝ) • x) - t * schur (lineQ u ((2 : ℝ) • x))) ≤
      Real.exp (-gap u x) * Real.exp (-(t * mass u x)) := by
  obtain ⟨_, hR, hS⟩ := line_geometry hx hdet
  have hM : gap u x + schur (lineQ u x) = mass u x := sub_add_cancel _ _
  rw [gap_smul u two_pos hdet, lineQ_smul,
    schur_smul _ two_pos (isUnit_iff_ne_zero.mpr hdet.ne'),
    ← Real.exp_add, Real.exp_le_exp, ← hM]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (show 0 ≤ gap u x from hS), mul_nonneg ht hR]

/-- The factor of (t) is absorbed by the exponential of the mass at the doubled parameters. -/
private theorem mul_exp_mass_le {t M c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hM : 2 * c ≤ M) :
    t * Real.exp (-(t * M)) ≤ 1 / (4 * c) := by
  have hM₀ : 0 ≤ M := (mul_nonneg two_pos.le hc.le).trans hM
  have he := mul_exp_neg_half_le (y := 2 * (t * M)) (by positivity)
  rw [show (2 * (t * M)) / 2 = t * M by ring] at he
  apply (le_div_iff₀ (by positivity : 0 < 4 * c)).2
  calc
    _ = (2 * c) * (2 * (t * Real.exp (-(t * M)))) := by ring
    _ ≤ M * (2 * (t * Real.exp (-(t * M)))) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 * (t * M)) * Real.exp (-(t * M)) := by ring
    _ ≤ 1 := he

/-- The pointwise bound after doubling the parameters includes the two reductions. -/
private theorem doubled_kernel_le {u : Fin m → Fin (L + 1) → ℝ} {p : Fin m → ℕ}
    {t c : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hc : 0 < c)
    {x : Fin m → ℝ} (hx : ∀ l, 0 < x l) (hdet : 0 < lineDet u x) (hM : 2 * c ≤ mass u x) :
    t * kernel u p t ((2 : ℝ) • x) ≤
      (2 ^ (∑ l, (p l - 1)) / (2 ^ (2 * L) * 4)) *
        ((wgt u p x * Real.exp (-gap u x)) / c) := by
  let A : ℝ := 2 ^ (∑ l, (p l - 1)) / 2 ^ (2 * L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw := wgt_nonneg p hx hdet
  rw [kernel, wgt_two u p hdet]
  calc
    _ ≤ t * (A * wgt u p x) * (Real.exp (-gap u x) * Real.exp (-(t * mass u x))) := by
      rw [← mul_assoc t]
      exact mul_le_mul_of_nonneg_left (doubled_exp_le ht ht₁ hx hdet) (by positivity)
    _ = (A * (wgt u p x * Real.exp (-gap u x))) * (t * Real.exp (-(t * mass u x))) := by ring
    _ ≤ (A * (wgt u p x * Real.exp (-gap u x))) * (1 / (4 * c)) :=
      mul_le_mul_of_nonneg_left (mul_exp_mass_le ht hc hM) (by positivity)
    _ = _ := by
      dsimp only [A]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring

/-- The Jacobian for doubling every coordinate is (2^m). -/
private theorem integral_double (g : (Fin m → ℝ) → ℝ) :
    (∫ x in orth (Fin m), g x) = 2 ^ m * ∫ x in orth (Fin m), g ((2 : ℝ) • x) := by
  let O := orth (Fin m)
  have hO : MeasurableSet O := measurableSet_orth
  have h (x : Fin m → ℝ) :
      O.indicator (fun y => g ((2 : ℝ) • y)) x = O.indicator g ((2 : ℝ) • x) := by
    have hmem := smul_mem_orth (show 0 < (2 : ℝ) by norm_num) x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.mp h))]
  rw [← integral_indicator hO, ← integral_indicator hO]
  simp_rw [h]
  rw [Measure.integral_comp_smul_of_nonneg volume (O.indicator g) 2 (hR := by norm_num),
    Module.finrank_pi, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- The sum of the weight exponents plus the Jacobian exponent is the original total power. -/
private theorem power_sum_with_dim (e : FastLab Unit)
    (hp : ∀ c : Fin e.on.length, 1 ≤ fastPower e c) :
    totalPower e = (∑ c : Fin e.on.length, (fastPower e c - 1)) + e.on.length := by
  rw [← fast_powers_sum e]
  calc
    _ = ∑ c : Fin e.on.length, ((fastPower e c - 1) + 1) :=
      sum_congr rfl fun c _ => (Nat.sub_add_cancel (hp c)).symm
    _ = _ := by simp [sum_add_distrib]

/-- The integral of the doubled kernel is controlled by the rounded fractional shell bound. -/
private theorem kernel_bound_of_pair {P : Prob} {k : ℕ} {e : FastLab Unit} {i j v : ℕ}
    {f : Fin e.on.length ↪ Fin (P.sec k).N} (hf : ∀ c, (f c : ℕ) = e.on[c.val])
    {a b : Fin e.on.length} (ha : (f a : ℕ) = i) (hb : (f b : ℕ) = j) (hab : a ≠ b)
    (hea : IsElectron (P.vecs k ∘ f) a) (heb : IsElectron (P.vecs k ∘ f) b)
    (hp : ∀ c : Fin e.on.length, 1 ≤ fastPower e c)
    (hm : ∀ c, ((P.sec k).var (f c)).b = 0) (hgeo : e.geo P k = true)
    (hint : (∫⁻ x in orth (Fin e.on.length), ENNReal.ofReal (pairDensity P k e i j x)) ≤
      ENNReal.ofReal (ofUnit v)) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    t * (∫ x in orth (Fin e.on.length), kernel (P.vecs k ∘ f) (fastPower e) t x) ≤
      (v : ℝ) * 2 ^ totalPower e / ((unit : ℝ) * facProd e.lab * 2 ^ (2 * P.L + 2)) := by
  let u := P.vecs k ∘ f
  let C : ℝ := 2 ^ (∑ c : Fin e.on.length, (fastPower e c - 1)) /
    (2 ^ (2 * P.L) * 4 * (facProd e.lab : ℝ))
  have hn := fast_factorials_pos e
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (x : Fin e.on.length → ℝ) (hx : x ∈ orth (Fin e.on.length)) :
      |t * kernel u (fastPower e) t ((2 : ℝ) • x)| ≤ C * pairDensity P k e i j x := by
    have hx' := mem_orth.mp hx
    have hx₂ (c : Fin e.on.length) : 0 < ((2 : ℝ) • x) c := mul_pos two_pos (hx' c)
    have hdet := fast_det_pos hf hgeo hx'
    have hdet₂ := fast_det_pos hf hgeo hx₂
    have hkernel : 0 ≤ kernel u (fastPower e) t ((2 : ℝ) • x) :=
      mul_nonneg (wgt_nonneg (fastPower e) hx₂ hdet₂) (Real.exp_nonneg _)
    rw [abs_of_nonneg (mul_nonneg ht hkernel)]
    have hc := mul_pos (Real.sqrt_pos.2 (hx' a)) (Real.sqrt_pos.2 (hx' b))
    refine (doubled_kernel_le ht ht₁ hc hx' hdet (two_sqrt_le_mass hx' hab hea heb)).trans_eq ?_
    rw [pair_density_eq hf ha hb hab hp hm hx']
    dsimp only [C]
    field_simp [hn.ne', hc.ne']
  have hbound := abs_integral_le_bound hC (ofUnit_nonneg v) hpoint hint
  have hreal := (le_abs_self _).trans hbound
  calc
    _ = (2 : ℝ) ^ e.on.length * ∫ x in orth (Fin e.on.length),
          t * kernel u (fastPower e) t ((2 : ℝ) • x) := by
      rw [← integral_const_mul, integral_double (fun x => t * kernel u (fastPower e) t x)]
    _ ≤ (2 : ℝ) ^ e.on.length * (C * ofUnit v) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by
      rw [power_sum_with_dim e hp, pow_add, pow_add, ofUnit]
      dsimp only [C]
      norm_num
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring

/-- The natural comparison gives the real bound after removing the rounding unit. -/
private theorem checked_real_bound {P : Prob} {e : FastLab Unit} {v : ℕ}
    (hv : v * 2 ^ totalPower e ≤ e.B * unit * facProd e.lab * 2 ^ (2 * P.L + 2)) :
    (v : ℝ) * 2 ^ totalPower e / ((unit : ℝ) * facProd e.lab * 2 ^ (2 * P.L + 2)) ≤ e.B := by
  have hf := fast_factorials_pos e
  have hU := unit_pos
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ((e.B : ℝ) * unit * facProd e.lab) * 2 ^ (2 * P.L + 2) := by exact_mod_cast hv
    _ = _ := by ring

/-- The edge limit in the fast coordinates is the integral of the dimension-four kernel. -/
private theorem fast_limit_value {L k K R den : ℕ} {D : ℤ} {secs : List Sec}
    {e : FastLab Unit} {es : List (ℕ × ℕ)} (fam : Fam L secs k K D R e.key)
    (hedge : edgeOk ((param L secs).sec k) L R e.key den es = true)
    {F : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hF : IsLim (param L secs) K e.key F t)
    {f : Fin e.on.length ↪ Fin ((param L secs).sec k).N}
    (hil : IsLab (param L secs) k f (fastPower e) none (idx _ e.key)) :
    F t = ∫ x in orth (Fin e.on.length),
      kernel ((param L secs).vecs k ∘ f) (fastPower e) t x := by
  let P := param L secs
  rw [limit_eq_integral ht.le hF (edge_limit fam hedge t ht),
    integral_reindex (integral_label_edge (P := P) hedge) hil 4 (1 - t)]
  refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
  exact (labDens_eq P k _ f (fastPower e) t x rfl rfl (mem_orth.mp hx)
    (fun c => fam.shell.shell.line (f c))
    (fun c => ⟨fam.b ((P.sec k).lines (f c)), (checked_line_edge hedge (f c)).2⟩)).1

/-- A label without numerators that does not converge on the mass shell: `t F t` is at most the
bound of the certificate for `0 < t ≤ 1`. -/
theorem mul_le_of_half :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R den : ℕ) (es : List (ℕ × ℕ)) (q Dd : ℕ)
    (e : FastLab Unit) (i j : ℕ), Fam L secs k K D R e.key →
    edgeOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R e.key den es = true →
    0 < Dd → q ≤ 2 * Dd → pairOk ⟨L, -1, 0, secs⟩ K k q Dd e i j = true →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim ⟨L, 0, -1, secs⟩ K e.key F t) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → t * F t ≤ e.B := by
  intro L secs k K D R den es q Dd e i j fam hedge hDd _ hpair F hF t ht ht₁
  let P := param L secs
  obtain ⟨hline, hgeo, hij, hi, hj, hei, hej, v, hsum, hv⟩ := pair_sum_checked hpair
  obtain ⟨f, hf, hil⟩ := fast_isLab (P := P) fam.hK hline
  obtain ⟨a, ha, hea⟩ := fast_electron hf hi hei
  obtain ⟨b, hb, heb⟩ := fast_electron hf hj hej
  have hab : a ≠ b := by
    intro h
    apply hij
    rw [← ha, ← hb, h]
  rw [fast_limit_value fam hedge ht (hF t ht) hil]
  have hbound := kernel_bound_of_pair hf ha hb hab hea heb hil.one_le
    (fun c => fam.b ((P.sec k).lines (f c))) hgeo (pair_integral_le hgeo hDd hsum) ht.le ht₁
  exact hbound.trans (checked_real_bound hv)

end

end QED.FourLoop.Ends

end
