/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.ShellRate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A label that does not converge on the mass shell

The external square is `-(1 - t)`. The powers of electrons are lowered.

* `edgeOk`: the check of the label;
* `exists_edge_rate`: the limit for `d → 4` is analytic for `t > 0`, and it is bounded by a
  negative power of `t` near `t = 0`, with all derivatives.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.DimReg.GaussCert hiding lineQ wgt

namespace QED.FourLoop.Ends

noncomputable section

/-- The check of a label without numerators that does not converge on the mass shell. The powers of
electrons are lowered: `es` has numbers of electrons with weights. -/
def edgeOk (S : Sec) (L R κ den : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  ((List.range S.N).all fun i => Nat.ble 6 (dgt κ i) &&
    decide ((S.var i).a = 0 ∧ (S.var i).u.getD L 0 = 0 ∨
      (S.var i).a = (S.var i).u.getD L 0 * (S.var i).u.getD L 0)) &&
  ((List.range S.M).all fun a => Nat.beq (dgt κ (S.N + a)) 6) &&
  (es.all fun e => Nat.blt e.2 S.N && Nat.blt 6 (dgt κ e.2) &&
    !decide ((S.var e.2).u.getD L 0 = 0)) &&
  (⟨den, lines S L κ den, 0, es.map fun e => (e.1, 2 ^ e.2)⟩ : Cert).ok L R

/-- The certificate uses a singleton mask for each weighted electron. -/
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

/-- The mass is at least the parameter of a line with nonzero integral external component. -/
private theorem electron_le_mass {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) {i : Fin m}
    (he : IsElectron (P.vecs k ∘ f) i) : x i ≤ mass (P.vecs k ∘ f) x := by
  let a := ((P.sec k).var (f i)).u.getD P.L 0
  have ha : (a : ℝ) ≠ 0 := he
  have haz : a ≠ 0 := Int.cast_ne_zero.mp ha
  have hsq : 1 ≤ a ^ 2 :=
    Int.add_one_le_iff.mpr (lt_of_le_of_ne (sq_nonneg a) (pow_ne_zero 2 haz).symm)
  have hs : (1 : ℝ) ≤ ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 := by
    change (1 : ℝ) ≤ (a : ℝ) ^ 2
    exact_mod_cast hsq
  calc
    x i ≤ ((P.vecs k ∘ f) i (Fin.last P.L)) ^ 2 * x i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (hx i).le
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

/-- A natural power times a decaying exponential is bounded on the nonnegative half-line. -/
private theorem nat_pow_exp_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ n * Real.exp (-(y / 2)) ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (y / 2) (by positivity) n
  rw [div_le_iff₀ (by positivity), div_pow] at h
  have h' := (div_le_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    y ^ n ≤ Real.exp (y / 2) * (n.factorial : ℝ) * 2 ^ n := h'
    _ = _ := by ring

/-- Exponential decay in the mass can pay for any nonnegative real power. -/
private theorem exp_mass_le {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t M : ℝ}, 0 < t → t ≤ 1 → 0 ≤ M →
      Real.exp (-(t * M / 2)) ≤ C * t ^ (-w) * (1 + M) ^ (-w) := by
  obtain ⟨n, hn⟩ := exists_nat_ge w
  let K : ℝ := 1 + 2 ^ n * (n.factorial : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.exp (1 / 2) * K, mul_nonneg (Real.exp_nonneg _) hK, ?_⟩
  intro t M ht ht₁ hM
  let y := t * (1 + M)
  have hbase : 0 < 1 + M := by linarith
  have hy : 0 < y := mul_pos ht hbase
  have hyK : y ^ w * Real.exp (-(y / 2)) ≤ K := by
    by_cases h : y ≤ 1
    · have h₁ : y ^ w ≤ 1 := Real.rpow_le_one hy.le h hw
      have h₂ : Real.exp (-(y / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hK₁ : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
      exact ((mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)).trans
        (by simpa only [one_mul] using h₂)).trans hK₁
    · have hpow : y ^ w ≤ y ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hn
      exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans
        ((nat_pow_exp_le n hy.le).trans (le_add_of_nonneg_left zero_le_one))
  have hdec : Real.exp (-(y / 2)) ≤ K * y ^ (-w) := by
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy w)]
    simpa only [mul_comm] using hyK
  calc
    Real.exp (-(t * M / 2)) = Real.exp (t / 2) * Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]
      ring
    _ ≤ Real.exp (1 / 2) * (K * y ^ (-w)) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hdec (Real.exp_nonneg _)
        (Real.exp_nonneg _)
    _ = _ := by dsimp [y]; rw [Real.mul_rpow ht.le hbase.le]; ring

variable {L m : ℕ}

/-- The determinant of the loop block of the selected lines. -/
private def lineDet (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (loopBlock (lineQ u x)).det

/-- The difference between the mass and the Schur complement. -/
private def gap (u : Fin m → Fin (L + 1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  mass u x - schur (lineQ u x)

/-- The weight of the line integral at a general dimension. -/
private def dimWeight (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (d : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  (∏ i, x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹) * lineDet u x ^ (-(d / 2))

/-- A density with no numerator has an affine exponent in the distance from the shell. -/
private theorem plain_density {P : Prob} {k m : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    (p : Fin m → ℕ) (d z : ℝ) (x : Fin m → ℝ) (hsq : P.sq z = -z)
    (hl : ∀ i, ((P.sec k).var (f i)).isLine P.L = true)
    (hb : ∀ i, ((P.sec k).var (f i)).b = 0)
    (ha : ∀ i, ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD P.L 0 ^ 2) :
    let u := P.vecs k ∘ f
    labDens P k f p none d z x =
      dimWeight u p d x * Real.exp (-gap u x - (1 - z) * schur (lineQ u x)) := by
  have hm : ∑ j, ext P k f x j * ((P.sec k).form P.L z).m j = mass (P.vecs k ∘ f) x := by
    rw [ext, sum_extend_mul, mass]
    refine sum_congr rfl fun i _ => ?_
    change x i * P.masses k z (f i) = _
    rw [line_constant z i (hb i) (ha i), mul_comm]
  let u := P.vecs k ∘ f
  let R := schur (lineQ u x)
  have hexp : -mass u x - (-z) * R = -(mass u x - R) - (1 - z) * R := by ring
  dsimp only
  rw [labDens, numFac, one_mul, gauss, label_form f z x hl, hm, hsq, neg_div, dimWeight,
    lineDet, gap, mul_assoc, hexp]

/-- On the orthant the Schur complement and its gap from the mass are nonnegative. -/
private theorem line_signs {u : Fin m → Fin (L + 1) → ℝ} {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (hdet : 0 < lineDet u x) :
    0 ≤ schur (lineQ u x) ∧ 0 ≤ gap u x := by
  let Q := lineQ u x
  change 0 < (loopBlock Q).det at hdet
  change 0 ≤ schur Q ∧ 0 ≤ mass u x - schur Q
  have hQ : Q.PosSemidef := by
    apply posSemidef_sum
    intro i _
    exact (posSemidef_vecMulVec_self_star (u i)).smul (hx i).le
  have hp : (loopBlock Q).PosDef :=
    (hQ.submatrix Fin.castSucc).posDef_iff_det_ne_zero.mpr hdet.ne'
  have hR : 0 ≤ schur Q := by
    have hsym : Q.IsSymm := isSymm_sum_vecMulVec u x
    apply nonneg_of_mul_nonneg_right _ hdet
    rw [det_loopBlock_mul_schur hsym hdet.ne']
    exact hQ.det_nonneg
  have hlast : Q (Fin.last L) (Fin.last L) = mass u x := by
    simp only [Q, lineQ, mass, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, pow_two]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨hR, ?_⟩
  rw [schur, hlast, sub_sub_cancel]
  exact hp.inv.posSemidef.dotProduct_mulVec_nonneg _

/-- The factorial normalization decreases the nonnegative weight. -/
private theorem dimWeight_le {u : Fin m → Fin (L + 1) → ℝ} (p : Fin m → ℕ)
    (d : ℝ) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (hdet : 0 ≤ lineDet u x) :
    0 ≤ dimWeight u p d x ∧
      dimWeight u p d x ≤ (∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) := by
  have hnonneg (i : Fin m) : 0 ≤ x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹ := by
    have := hx i
    positivity
  have hD := Real.rpow_nonneg hdet (-(d / 2))
  refine ⟨mul_nonneg (prod_nonneg fun i _ => hnonneg i) hD, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hD
  refine prod_le_prod₀ (fun i _ => hnonneg i) fun i _ => ?_
  have hi : (1 : ℝ) ≤ (p i - 1).factorial := by exact_mod_cast Nat.factorial_pos (p i - 1)
  have hpow := pow_nonneg (hx i).le (p i - 1)
  exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hi) hpow).trans_eq (mul_one _)

/-- Splitting the exponential isolates decay in the full mass. -/
private theorem split_decay {S R M t : ℝ} (hM : M = S + R) (hS : 0 ≤ S) (ht : t ≤ 1) :
    Real.exp (-S - t * R / 2) ≤ Real.exp (-(t * M / 2)) * Real.exp (-(1 / 2 * S)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_nonneg (sub_nonneg.mpr ht) hS
  rw [hM]
  nlinarith only [this]

/-- The damped kernel is bounded by the power of the parameter times the circuit majorant. -/
private theorem kernel_le {u : Fin m → Fin (L + 1) → ℝ} {N den : ℕ} {f : Fin m ↪ Fin N}
    (p : Fin m → ℕ) (es : List (ℕ × ℕ)) {x : Fin m → ℝ} {C d t : ℝ}
    (hx : ∀ i, 0 < x i) (hdet : 0 < lineDet u x) (ht : t ∈ Ioc (0 : ℝ) 1)
    (he : ∀ e ∈ es, ∃ i, (f i : ℕ) = e.2 ∧ x i ≤ mass u x)
    (hC : 0 ≤ C)
    (hExp : Real.exp (-(t * mass u x / 2)) ≤
      C * t ^ (-edgeWeight den es) * (1 + mass u x) ^ (-edgeWeight den es)) :
    dimWeight u p d x * Real.exp (-gap u x - t * schur (lineQ u x) / 2) ≤
      (C * t ^ (-edgeWeight den es)) *
        ((∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) *
          circ f den (es.map fun e => (e.1, 2 ^ e.2)) x * Real.exp (-(1 / 2 * gap u x))) := by
  have hM : 0 ≤ mass u x := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i).le
  have hc := mass_pow_le_circ (den := den) hM hx es he
  have hCt : 0 ≤ C * t ^ (-edgeWeight den es) :=
    mul_nonneg hC (Real.rpow_nonneg ht.1.le _)
  have hd := dimWeight_le (u := u) p d hx hdet.le
  have hE := split_decay (show mass u x = gap u x + schur (lineQ u x) by simp [gap])
    (line_signs hx hdet).2 ht.2
  have hbound := hExp.trans (mul_le_mul_of_nonneg_left hc hCt)
  calc
    _ ≤ ((∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2))) *
        Real.exp (-gap u x - t * schur (lineQ u x) / 2) :=
      mul_le_mul_of_nonneg_right hd.2 (Real.exp_nonneg _)
    _ ≤ ((∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2))) *
        ((C * t ^ (-edgeWeight den es)) *
          circ f den (es.map fun e => (e.1, 2 ^ e.2)) x * Real.exp (-(1 / 2 * gap u x))) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)))
        (hd.1.trans hd.2)
    _ = _ := by ring

/-- The powers of the lines, the Schur complement and the gap are measurable. -/
private theorem measurable_parts (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) :
    Measurable (dimWeight u p 4) ∧ Measurable (gap u) ∧ Measurable (schur ∘ lineQ u) := by
  have hQ : Continuous (lineQ u) := by
    apply continuous_matrix
    intro i j
    simp only [lineQ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hB := hQ.matrix_submatrix Fin.castSucc Fin.castSucc
  have hD : Measurable (lineDet u) := hB.matrix_det.measurable
  have hI (i j : Fin L) : Measurable fun x => (loopBlock (lineQ u x))⁻¹ i j := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hD.inv.mul (hB.matrix_adjugate.matrix_elem i j).measurable
  have hR : Measurable (schur ∘ lineQ u) := by
    simp only [Function.comp_def, schur, dotProduct, mulVec]
    exact (hQ.matrix_elem _ _).measurable.sub
      (Finset.measurable_sum _ fun i _ => (hQ.matrix_elem _ _).measurable.mul
        (Finset.measurable_sum _ fun j _ => (hI i j).mul (hQ.matrix_elem _ _).measurable))
  have hM : Measurable (mass u) := by
    unfold mass
    fun_prop
  refine ⟨?_, hM.sub hR, hR⟩
  unfold dimWeight
  exact (Finset.measurable_prod _ fun i _ =>
    ((measurable_pi_apply i).pow_const _).mul measurable_const).mul (hD.pow_const _)

/-- The certificate gives a common power bound for nearby dimensions and small positive `t`. -/
private theorem checked_majorant {P : Prob} {k R κ den : ℕ} {D : ℤ} {es : List (ℕ × ℕ)}
    (hs : P.Shell k 0 D) (hb : ∀ i : Fin (P.sec k).N, ((P.sec k).var i).b = 0)
    (hr : rankOk (P.sec k).N (P.bases k) R = true)
    (hl : edgeOk (P.sec k) P.L R κ den es = true) :
    let f := lineEmb (P.sec k) κ
    let p := fun i => dgt κ (f i) - 6
    let u := P.vecs k ∘ f
    (∃ q, IsBase (loopPart u) q) ∧
      (∀ x ∈ orth (Fin (selected (P.sec k) κ).length), 0 < lineDet u x) ∧
      ∃ δ > 0, ∃ h : _ → ℝ, IntegrableOn h (orth (Fin (selected (P.sec k) κ).length)) ∧
        ∀ d : ℝ, |d - 4| ≤ δ → ∀ t ∈ Ioc (0 : ℝ) 1,
          ∀ x ∈ orth (Fin (selected (P.sec k) κ).length),
            dimWeight u p d x * Real.exp (-gap u x - t * schur (lineQ u x) / 2) ≤
              t ^ (-edgeWeight den es) * h x := by
  intro f p u
  let c := edgeCert (P.sec k) P.L κ den es
  have hc : c.ok P.L R = true := by
    simp only [edgeOk, Bool.and_eq_true] at hl
    exact hl.2
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have he (e : ℕ × ℕ) (he : e ∈ es) :
      ∃ i, (f i : ℕ) = e.2 ∧ IsElectron u i := checked_electron hl he
  have hm : ∀ e ∈ c.cs, ∃ i, e.2.testBit (f i) = true := by
    intro e h
    change e ∈ es.map (fun a => (a.1, 2 ^ a.2)) at h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, _⟩ := he a ha
    exact ⟨i, by simp only [Nat.testBit_two_pow, hi, decide_true]⟩
  have hconv := checked_conv_edge hr hl hc
  have hbase := base_of_choices (c := c) hm hconv
  have hline : ∀ i, ((P.sec k).var (f i)).isLine P.L = true := fun i => hs.shell.line (f i)
  have hdet (x) (hx : x ∈ orth _) : 0 < lineDet u x := by
    rw [lineDet, show u = P.vecs k ∘ f from rfl, ← label_form f 0 x hline]
    exact det_pos_zero hs hbase hx
  refine ⟨hbase, hdet, ?_⟩
  obtain ⟨δ, hδ, h, hh, hd⟩ := exists_common_bound P k _ D f p c (1 / 2) (by norm_num)
    hs hb hden (integral_label_edge hl).one_le
    (fun i => by dsimp only [c]; rw [cert_lines_edge, List.map_ofFn, getD_ofFn]; rfl) hm hconv
  have hw : 0 ≤ edgeWeight den es := by
    unfold edgeWeight
    positivity
  obtain ⟨C, hC, hExp⟩ := exp_mass_le hw
  refine ⟨δ, hδ, fun x => C * h x, hh.const_mul _, fun d hdim t ht x hx => ?_⟩
  have hpos := mem_orth.mp hx
  have hM : 0 ≤ mass u x := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hpos i).le
  have hxe (e : ℕ × ℕ) (ha : e ∈ es) : ∃ i, (f i : ℕ) = e.2 ∧ x i ≤ mass u x := by
    obtain ⟨i, hi, hiE⟩ := he e ha
    exact ⟨i, hi, electron_le_mass hpos hiE⟩
  have hmass : ∑ i, P.masses k 0 (f i) * x i = mass u x := by
    exact sum_congr rfl fun i _ => by
      rw [line_constant 0 i (hb (f i)) (checked_line_edge hl (f i)).2]
  have hmajor := hd d hdim x hx
  simp only [c, edgeCert, Nat.cast_zero] at hmajor
  change (∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) *
      (1 + mass u x ^ ((0 : ℝ) / den)) * circ f den (es.map fun e => (e.1, 2 ^ e.2)) x *
      Real.exp (-(1 / 2 * ((∑ i, P.masses k 0 (f i) * x i) - schur (lineQ u x)))) ≤ h x
      at hmajor
  rw [hmass, zero_div, Real.rpow_zero] at hmajor
  have hdet' := hdet x hx
  have hW : 0 ≤ (∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) :=
    mul_nonneg (prod_nonneg fun i _ => pow_nonneg (hpos i).le _) (Real.rpow_nonneg hdet'.le _)
  have hCirc : 0 ≤ circ f den (es.map fun e => (e.1, 2 ^ e.2)) x :=
    (Real.rpow_nonneg (show 0 ≤ 1 + mass u x by positivity) _).trans
      (mass_pow_le_circ hM hpos es hxe)
  have hdrop : (∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) * 1 ≤
      (∏ i, x i ^ (p i - 1)) * lineDet u x ^ (-(d / 2)) * (1 + 1) :=
    mul_le_mul_of_nonneg_left (by norm_num) hW
  rw [← mul_assoc, mul_comm (t ^ (-edgeWeight den es)) C]
  apply (kernel_le p es hpos hdet' ht hxe hC (hExp ht.1 ht.2 hM)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (Real.rpow_nonneg ht.1.le _))
  simpa only [mul_one, gap] using
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdrop hCirc)
      (Real.exp_nonneg _)).trans hmajor

/-- At a nonnegative Schur complement the weighted exponential decreases with its parameter. -/
private theorem kernel_antitone {W S R r t : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (hrt : r ≤ t) :
    W * Real.exp (-S - t * R) ≤ W * Real.exp (-S - r * R) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hrt hR) _)) hW

/-- Each positive parameter has a smaller positive parameter of size at most one. -/
private theorem smaller_parameter {t : ℝ} (ht : 0 < t) :
    ∃ r ∈ Ioc (0 : ℝ) 1, r < t := by
  refine ⟨min (t / 2) 1, ⟨lt_min (by positivity) zero_lt_one, min_le_right _ _⟩, ?_⟩
  exact (min_le_left _ _).trans_lt (by linarith)

/-- A single power majorant gives analyticity and all Euler derivative estimates. -/
private theorem lap_of_majorant (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (w : ℝ)
    (h : (Fin m → ℝ) → ℝ) (hh : IntegrableOn h (orth (Fin m)))
    (hdet : ∀ x ∈ orth (Fin m), 0 < lineDet u x)
    (hdom : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ orth (Fin m),
      dimWeight u p 4 x * Real.exp (-gap u x - t * schur (lineQ u x) / 2) ≤ t ^ (-w) * h x) :
    let F := lap (volume.restrict (orth (Fin m))) (dimWeight u p 4) 0 (gap u) (schur ∘ lineQ u)
    AnalyticOnNhd ℝ F (Ioi 0) ∧
      ∀ n : ℕ, ∃ C, ∀ t ∈ Ioo (0 : ℝ) 1, |theta^[n] F t| ≤ C * t ^ (-w) := by
  intro F
  obtain ⟨hA, hS, hR⟩ := measurable_parts u p
  let μ := volume.restrict (orth (Fin m))
  have hae := ae_restrict_mem (μ := (volume : Measure (Fin m → ℝ))) measurableSet_orth
  have hR₀ : ∀ᵐ x ∂μ, 0 ≤ (schur ∘ lineQ u) x := hae.mono fun x hx =>
    (line_signs (mem_orth.mp hx) (hdet x hx)).1
  have hW (x) (hx : x ∈ orth (Fin m)) : 0 ≤ dimWeight u p 4 x :=
    (dimWeight_le p 4 (mem_orth.mp hx) (hdet x hx).le).1
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, hrt⟩ := smaller_parameter ht
    have hpos : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.1.trans hs
    have hbound := lap_bound _ _ μ (dimWeight u p 4) 0 (gap u) (schur ∘ lineQ u)
      (fun x => r ^ (-w) * h x) (Ioi r) 0 hA measurable_const hS hR isOpen_Ioi hpos hR₀
      (hh.const_mul _) ?_
    · exact hbound.1 t hrt
    · intro s hs
      filter_upwards [hae, hR₀] with x hx hxR
      simp only [Pi.zero_apply, abs_zero, mul_zero, add_zero, abs_of_nonneg (hW x hx),
        Function.comp_apply, Real.rpow_zero, one_mul] at ⊢
      have hmono := kernel_antitone (S := gap u x) (hW x hx) hxR
        (div_le_div_of_nonneg_right hs.le (show 0 ≤ (2 : ℝ) by norm_num))
      simp only [div_mul_eq_mul_div] at hmono
      exact hmono.trans (hdom r hr x hx)
  · have hpos : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
    refine (lap_bound _ _ μ (dimWeight u p 4) 0 (gap u) (schur ∘ lineQ u) h
      (Ioo 0 1) (-w) hA measurable_const hS hR isOpen_Ioo hpos hR₀ hh ?_).2
    intro t ht
    filter_upwards [hae] with x hx
    simpa only [Pi.zero_apply, abs_zero, mul_zero, add_zero, abs_of_nonneg (hW x hx),
      Function.comp_apply] using hdom t ⟨ht.1, ht.2.le⟩ x hx

/-- A positive lower bound on the parameter holds on a product neighborhood of the limit. -/
private theorem eventually_near {δ t r : ℝ} (hδ : 0 < δ) (hrt : r < t) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Iic 1] (1 - t),
      |q.1 - 4| ≤ δ ∧ r ≤ 1 - q.2 := by
  have hd : ∀ᶠ d : ℝ in 𝓝 4, |d - 4| < δ := by
    filter_upwards [Metric.ball_mem_nhds (4 : ℝ) hδ] with d hd
    simpa only [Metric.mem_ball, Real.dist_eq] using hd
  have hz : ∀ᶠ z : ℝ in 𝓝[Iic 1] (1 - t), z < 1 - r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  exact (hd.prod_mk hz).mono fun q hq => ⟨hq.1.le, by linarith [hq.2]⟩

/-- Dimensions in the approaching filter are irrational. -/
private theorem eventually_irr : ∀ᶠ d : ℝ in toFour, Irr d :=
  toFour_dims.mono fun _ hd q hq => hd.2.2 ⟨q, by exact_mod_cast hq.symm⟩

/-- The parameter-integral representation gives the limit at each positive distance. -/
private theorem tends_to_lap {P : Prob} {k m K κ : ℕ} {f : Fin m ↪ Fin (P.sec k).N}
    {p : Fin m → ℕ} {δ w : ℝ} {h : (Fin m → ℝ) → ℝ}
    (hil : IsLab P k f p none (idx _ κ))
    (hbase : ∃ q, IsBase (loopPart (P.vecs k ∘ f)) q)
    (hfine : ∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k)
    (hK : (P.sec k).K = K) (hk : κ / 16 ^ K = k)
    (hδ : 0 < δ) (hh : IntegrableOn h (orth (Fin m))) :
    let u := P.vecs k ∘ f
    let F := lap (volume.restrict (orth (Fin m))) (dimWeight u p 4) 0 (gap u) (schur ∘ lineQ u)
    (∀ x ∈ orth (Fin m), 0 < lineDet u x) →
    (∀ d : ℝ, |d - 4| ≤ δ → ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x ∈ orth (Fin m),
      dimWeight u p d x * Real.exp (-gap u x - r * schur (lineQ u x) / 2) ≤ r ^ (-w) * h x) →
    (∀ d z x, labDens P k f p none d z x =
      dimWeight u p d x * Real.exp (-gap u x - (1 - z) * schur (lineQ u x))) →
    ∀ t : ℝ, 0 < t → IsLim P K κ F t := by
  intro u F hdet hdom hdens t ht
  obtain ⟨r, hr, hrt⟩ := smaller_parameter ht
  let g := fun x => r ^ (-w) * h x
  have hg : IntegrableOn g (orth (Fin m)) := hh.const_mul _
  have hbound : ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Iic 1] (1 - t),
      ∀ x ∈ orth (Fin m), |labDens P k f p none q.1 q.2 x| ≤ g x := by
    filter_upwards [eventually_near hδ hrt] with q hq x hx
    have hx' := mem_orth.mp hx
    have hW := (dimWeight_le p q.1 hx' (hdet x hx).le).1
    have hR := (line_signs hx' (hdet x hx)).1
    rw [hdens, abs_of_nonneg (mul_nonneg hW (Real.exp_nonneg _))]
    have hrt' : r / 2 ≤ 1 - q.2 := by linarith [hr.1, hq.2]
    have hmono := kernel_antitone (S := gap u x) hW hR hrt'
    simp only [div_mul_eq_mul_div] at hmono
    exact hmono.trans (hdom q.1 hq.1 r hr x hx)
  have hz : 1 - t ∈ Iic (1 : ℝ) := by
    exact sub_le_self _ ht.le
  have hlim := tendsto_val P k m f p none (idx _ κ) (Iic 1) (1 - t) g toFour hil hz
    (fun d z hi _ hz => hfine d z hi hz) hbase hg hbound
    inferInstance nhdsWithin_le_nhds eventually_irr
  have hInt : (∫ x in orth (Fin m), labDens P k f p none 4 (1 - t) x) = F t := by
    unfold F lap
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      rw [hdens]
      simp only [Pi.zero_apply, mul_zero, add_zero, Function.comp_apply]
      rw [show 1 - (1 - t) = t by ring]
  rw [hInt] at hlim
  simpa only [IsLim, Prob.packVal_eq hK hk] using hlim.2

/-- A label that does not converge on the mass shell: the limit is analytic for `t > 0`, and it
is at most `t ^ (-w)` near `t = 0`, with all derivatives; `w` is the sum of the weights. -/
theorem exists_edge_rate :
  ∀ (L : ℕ) (secs : List Sec), let P₀ : Prob := ⟨L, -1, 0, secs⟩; let P : Prob := ⟨L, 0, -1, secs⟩
  ∀ (k K : ℕ) (D : ℤ) (R κ den : ℕ) (es : List (ℕ × ℕ)), P₀.Shell k 0 D →
    (∀ i : Fin ((P.sec k).N + (P.sec k).M), ((P.sec k).var i).b = 0) →
    (∀ d z : ℝ, Irr d → z ≤ 1 → P.Fine d z k) → (P.sec k).N + (P.sec k).M = K →
    κ / 16 ^ K = k → rankOk (P.sec k).N (P.bases k) R = true →
    edgeOk (P.sec k) L R κ den es = true →
    ∃ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim P K κ F t) ∧ AnalyticOnNhd ℝ F (Set.Ioi 0) ∧
      ∀ n : ℕ, ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |theta^[n] F t| ≤ C * t ^ (-(((es.map Prod.fst).sum : ℕ) : ℝ) / den) := by
  intro L secs P₀ P k K D R κ den es hs hb₀ hfine hK hk hr hl
  let f := lineEmb (P.sec k) κ
  let p := fun i => dgt κ (f i) - 6
  let u := P.vecs k ∘ f
  have hb (i : Fin (P.sec k).N) : ((P.sec k).var i).b = 0 :=
    hb₀ ((P.sec k).lines i)
  have ha (i) : ((P.sec k).var (f i)).a = ((P.sec k).var (f i)).u.getD L 0 ^ 2 :=
    (checked_line_edge hl (f i)).2
  have hline : ∀ i, ((P.sec k).var (f i)).isLine L = true := fun i => hs.shell.line (f i)
  have hdens (d z) (x : Fin (selected (P.sec k) κ).length → ℝ) :
      labDens P k f p none d z x =
        dimWeight u p d x * Real.exp (-gap u x - (1 - z) * schur (lineQ u x)) :=
    plain_density p d z x (by norm_num [P, Prob.sq]) hline (fun i => hb (f i)) ha
  obtain ⟨hbase, hdet, δ, hδ, h, hh, hdom⟩ := checked_majorant (P := P₀) hs hb hr hl
  have hLap := lap_of_majorant u p (edgeWeight den es) h hh hdet
    (hdom 4 (by simpa only [sub_self, abs_zero] using hδ.le))
  refine ⟨_, ?_, hLap.1, ?_⟩
  · exact tends_to_lap (integral_label_edge hl) hbase hfine hK hk hδ hh hdet hdom hdens
  · simpa only [edgeWeight, neg_div] using hLap.2

end

end QED.FourLoop.Ends

end
