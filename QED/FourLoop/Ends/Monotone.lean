/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Family
public import QED.FourLoop.Ends.EdgeRate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Bounds of the limits of labels without numerators

The external square is `-(1 - t)`.

* `antitone_shell`, `antitone_edge`: **the limit is not negative and does not increase with `t`**;
* `mul_le_shell`: for a label that does not converge on the mass shell, `t F t` is bounded by the
  value on the mass shell of a label with a lower power of one electron.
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

namespace QED.FourLoop.Ends

noncomputable section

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

/-- The dimension-four density of the packed label `κ` of the sector `k`, without a numerator. -/
private abbrev labelKernel (P : Prob) (k κ : ℕ) :=
  kernel (P.vecs k ∘ emb P k κ) (powers P k κ)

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

/-- Nonnegative weights and Schur complements give nonnegative, decreasing integrals. -/
private theorem kernel_integral_order {u : Fin m → Fin (L + 1) → ℝ} {p : Fin m → ℕ}
    {T : Set ℝ} (hdet : ∀ x ∈ orth (Fin m), 0 < lineDet u x)
    (hint : ∀ t ∈ T, IntegrableOn (kernel u p t) (orth (Fin m))) :
    AntitoneOn (fun t => ∫ x in orth (Fin m), kernel u p t x) T ∧
      ∀ t ∈ T, 0 ≤ ∫ x in orth (Fin m), kernel u p t x := by
  refine ⟨fun s hs t ht hst => ?_, fun t _ => ?_⟩
  · refine setIntegral_mono_on (hint t ht) (hint s hs) measurableSet_orth fun x hx => ?_
    have hw := wgt_nonneg p (mem_orth.mp hx) (hdet x hx)
    have hR := (line_geometry (mem_orth.mp hx) (hdet x hx)).2.1
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hst hR) _)) hw
  · exact setIntegral_nonneg measurableSet_orth fun x hx =>
      mul_nonneg (wgt_nonneg p (mem_orth.mp hx) (hdet x hx)) (Real.exp_nonneg _)

/-- A limit at an admissible parameter is unique. -/
private theorem limit_eq {P : Prob} {K κ : ℕ} {F G : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF : IsLim P K κ F t) (hG : IsLim P K κ G t) : F t = G t := by
  have : (𝓝[Set.Iic (1 : ℝ)] (1 - t)).NeBot :=
    nhdsWithin_neBot_of_mem (sub_le_self _ ht)
  exact Complex.ofReal_injective (tendsto_nhds_unique hF hG)

/-- A local majorant identifies the integral with the limit of the packed label. -/
private theorem integral_of_bound {secs : List Sec} {k K κ R : ℕ} {D : ℤ}
    {f : Fin m ↪ Fin ((param L secs).sec k).N} {p : Fin m → ℕ} {t : ℝ}
    {g : (Fin m → ℝ) → ℝ} (fam : Fam L secs k K D R κ) (ht : 0 ≤ t)
    (hil : IsLab (param L secs) k f p none (idx _ κ))
    (hbase : ∃ q, IsBase (loopPart ((param L secs).vecs k ∘ f)) q)
    (ha : ∀ j, (((param L secs).sec k).var (f j)).a =
      (((param L secs).sec k).var (f j)).u.getD L 0 ^ 2)
    (hg : IntegrableOn g (orth (Fin m)))
    (hdom : ∀ᶠ q : ℝ × ℝ in 𝓝 4 ×ˢ 𝓝[Set.Iic 1] (1 - t),
      ∀ x ∈ orth (Fin m), |labDens (param L secs) k f p none q.1 q.2 x| ≤ g x) :
    let u := (param L secs).vecs k ∘ f
    IntegrableOn (kernel u p t) (orth (Fin m)) ∧
      IsLim (param L secs) K κ (fun s => ∫ x in orth (Fin m), kernel u p s x) t := by
  intro u
  have h := tendsto_val (param L secs) k m f p none (idx _ κ) (Set.Iic 1) (1 - t) g
    toFour hil (sub_le_self _ ht) (fun d z hi _ hz => fam.fine d z hi hz) hbase hg hdom
    inferInstance nhdsWithin_le_nhds toFour_irr
  have hdens (x) (hx : x ∈ orth (Fin m)) :
      labDens (param L secs) k f p none 4 (1 - t) x = kernel u p t x :=
    (labDens_eq (param L secs) k m f p t x rfl rfl (mem_orth.mp hx)
      (fun j => fam.shell.shell.line (f j))
      (fun j => ⟨fam.b (((param L secs).sec k).lines (f j)), ha j⟩)).1
  refine ⟨h.1.congr_fun hdens measurableSet_orth, ?_⟩
  have hlim := h.2
  rw [setIntegral_congr_fun measurableSet_orth hdens] at hlim
  simpa only [IsLim, Prob.packVal_eq (show ((param L secs).sec k).K = K from fam.hK)
    fam.hk] using hlim

/-- The shell check provides the canonical integral at every nonnegative parameter. -/
private theorem shell_integral {secs : List Sec} {k K κ R : ℕ} {D : ℤ} {e : Lab}
    (fam : Fam L secs k K D R κ)
    (hl : labOk ((param L secs).sec k) L R κ e = true) (he : e.b = none) :
    let P := param L secs
    (∀ x ∈ orth (Fin (count P k κ)), 0 < lineDet (P.vecs k ∘ emb P k κ) x) ∧
    ∀ t, 0 ≤ t → IntegrableOn (labelKernel P k κ t) (orth (Fin (count P k κ))) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ)), labelKernel P k κ s x) t := by
  intro P
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let c := e.cert (P.sec k) L κ
  let f := emb P k κ
  let p := powers P k κ
  have hl' : labOk (P.sec k) L R κ e = true := hl
  simp only [labOk, Bool.and_eq_true] at hl'
  have hc : c.ok L R = true := hl'.2
  have hn := hl'.1.2
  simp only [numOk, he, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at hn
  have hd (j : Fin ((P.sec k).N + (P.sec k).M)) (hj : (P.sec k).N ≤ (j : ℕ)) :
      dgt κ j = 6 := by
    have hj' : (j : ℕ) < (P.sec k).N + (P.sec k).M := j.isLt
    have h := hn.2 ((j : ℕ) - (P.sec k).N) (by omega)
    rwa [show (P.sec k).N + ((j : ℕ) - (P.sec k).N) = j by omega] at h
  have hil : IsLab P k f p none (idx _ κ) :=
    integral_label (P := P) hl (by simp) (by simpa only [reduceCtorEq, ite_false] using hd)
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have hm : ∀ a ∈ c.cs, ∃ j, a.2.testBit (f j) = true :=
    fun _ ha => (cert_circuit hc ha).2
  have hconv := checked_conv (P := P₀) fam.rank hl hc
  have hbase := base_of_choices (P := P₀) hm hconv
  have hp (j : Fin (count P k κ)) : (c.ls.map (·.nu)).getD j 0 = c.den * p j := by
    dsimp only [c]
    rw [cert_lines, List.map_ofFn, getD_ofFn]
    rfl
  have ha (j : Fin (count P k κ)) : ((P.sec k).var (f j)).a =
      ((P.sec k).var (f j)).u.getD L 0 ^ 2 := (checked_line hl (f j)).2
  have hnum : NumOk P k f c.den (masks e.cv) (masks e.cw) none :=
    by simp [NumOk, masks, hn.1.1, hn.1.2]
  refine ⟨fun x hx => lineDet_pos fam.shell hbase hx, fun t ht => ?_⟩
  obtain ⟨δ, hδ, g, hg, hbound⟩ := exists_label_bound L secs k _ D f p none c
    (masks e.cv) (masks e.cw) (2 - (1 - t)) fam.shell (fun j => fam.b ((P.sec k).lines j))
    hden hil.one_le hp rfl ha hnum hm hconv
  exact integral_of_bound fam ht hil hbase ha hg (eventually_bounded hδ hbound)

/-- Replace the stated limits with their integral representations before comparing them. -/
private theorem order_of_integral_limits {P : Prob} {k K κ : ℕ}
    {T : Set ℝ} {F : ℝ → ℝ} (hT : ∀ t ∈ T, 0 ≤ t) (hF : ∀ t ∈ T, IsLim P K κ F t)
    (hdet : ∀ x ∈ orth (Fin (count P k κ)), 0 < lineDet (P.vecs k ∘ emb P k κ) x)
    (h : ∀ t ∈ T, IntegrableOn (labelKernel P k κ t) (orth (Fin (count P k κ))) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ)), labelKernel P k κ s x) t) :
    AntitoneOn F T ∧ ∀ t ∈ T, 0 ≤ F t := by
  have heq (t) (ht : t ∈ T) := limit_eq (hT t ht) (hF t ht) (h t ht).2
  obtain ⟨hmono, hpos⟩ := kernel_integral_order hdet (fun t ht => (h t ht).1)
  refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_⟩
  · rw [heq s hs, heq t ht]
    exact hmono hs ht hst
  · rw [heq t ht]
    exact hpos t ht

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
private theorem exp_split {S R r : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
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

/-- The edge check provides the canonical integral at every strictly positive parameter. -/
private theorem edge_integral {secs : List Sec} {k K κ R den : ℕ} {D : ℤ}
    {es : List (ℕ × ℕ)} (fam : Fam L secs k K D R κ)
    (hl : edgeOk ((param L secs).sec k) L R κ den es = true) :
    let P := param L secs
    (∀ x ∈ orth (Fin (count P k κ)), 0 < lineDet (P.vecs k ∘ emb P k κ) x) ∧
    ∀ t, 0 < t → IntegrableOn (labelKernel P k κ t) (orth (Fin (count P k κ))) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ)), labelKernel P k κ s x) t := by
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
  refine ⟨hdet, fun t ht => ?_⟩
  let r := min (t / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  have hrt : r < t := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C, hC, hdec⟩ := exp_mass_bound (edgeWeight den es) (show 0 < r / 2 by positivity)
  refine integral_of_bound fam ht.le hil hbase ha (hg.const_mul C) ?_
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

/-- The density on the shell with the gap in the exponent halved. -/
private def halfGap (u : Fin m → Fin (L + 1) → ℝ) (p : Fin m → ℕ) (x : Fin m → ℝ) : ℝ :=
  wgt u p x * Real.exp (-(1 / 2 * gap u x))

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
      (2 : ℝ) ^ (∑ j, (p j - 1)) * (∏ j, x j ^ (p j - 1) * ((p j - 1).factorial : ℝ)⁻¹) := by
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

/-- The substitution by twice the parameters removes the factor one half in the gap. -/
private theorem integral_halfGap {u : Fin m → Fin (L + 1) → ℝ} {p : Fin m → ℕ}
    (hdet : ∀ x ∈ orth (Fin m), 0 < lineDet u x)
    (hint : IntegrableOn (kernel u p 0) (orth (Fin m))) :
    let A : ℝ := 2 ^ (∑ j, (p j - 1)) / 2 ^ (2 * L)
    IntegrableOn (halfGap u p) (orth (Fin m)) ∧
      (∫ x in orth (Fin m), halfGap u p x) =
        A * 2 ^ m * ∫ x in orth (Fin m), kernel u p 0 x := by
  intro A
  let O := orth (Fin m)
  let g := O.indicator (kernel u p 0)
  let h := O.indicator (halfGap u p)
  have hO : MeasurableSet O := measurableSet_orth
  have hh (x : Fin m → ℝ) : h x = A * g ((2 : ℝ)⁻¹ • x) := by
    have hmem := smul_mem_orth (show 0 < (2 : ℝ)⁻¹ by norm_num) x
    change O.indicator (halfGap u p) x = A * O.indicator (kernel u p 0) ((2 : ℝ)⁻¹ • x)
    by_cases hx : x ∈ O
    · have hy : (2 : ℝ)⁻¹ • x ∈ O := hmem.mpr hx
      let y := (2 : ℝ)⁻¹ • x
      have hxy : (2 : ℝ) • y = x := by simp [y, smul_smul]
      rw [indicator_of_mem hx, indicator_of_mem hy]
      have hscale : halfGap u p ((2 : ℝ) • y) = A * kernel u p 0 y := by
        rw [halfGap, wgt_two u p (hdet y hy), gap_smul u (by norm_num) (hdet y hy), kernel]
        rw [zero_mul, sub_zero, show (1 / 2 : ℝ) * (2 * gap u y) = gap u y by ring, mul_assoc]
      rwa [hxy] at hscale
    · have hy : (2 : ℝ)⁻¹ • x ∉ O := fun hy => hx (hmem.mp hy)
      rw [indicator_of_notMem hx, indicator_of_notMem hy, mul_zero]
  refine ⟨?_, ?_⟩
  · apply (integrable_indicator_iff hO).mp
    have hg : Integrable g := hint.integrable_indicator hO
    have hd := (hg.comp_smul (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)).const_mul A
    exact hd.congr (Eventually.of_forall fun x => (hh x).symm)
  · rw [← integral_indicator hO, ← integral_indicator hO]
    change (∫ x, h x) = A * 2 ^ m * ∫ x, g x
    simp_rw [hh]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g (by norm_num),
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Increasing one power multiplies the normalized weight by its line parameter over the power. -/
private theorem wgt_raise {u : Fin m → Fin (L + 1) → ℝ} {p p' : Fin m → ℕ}
    {x : Fin m → ℝ} {j : Fin m} (hj : 0 < p' j) (hraise : p j = p' j + 1)
    (heq : ∀ i, i ≠ j → p i = p' i) : wgt u p x = x j / (p' j : ℝ) * wgt u p' x := by
  let a (i : Fin m) := x i ^ (p i - 1) * ((p i - 1).factorial : ℝ)⁻¹
  let b (i : Fin m) := x i ^ (p' i - 1) * ((p' i - 1).factorial : ℝ)⁻¹
  have hab (i : Fin m) (hi : i ∈ univ.erase j) : a i = b i := by
    simp only [a, b, heq i (mem_erase.mp hi).1]
  have hj' : p' j - 1 + 1 = p' j := by omega
  have hs : p j - 1 = (p' j - 1) + 1 := by omega
  have haj : a j = x j / (p' j : ℝ) * b j := by
    dsimp only [a, b]
    rw [hs, pow_succ, Nat.factorial_succ, Nat.cast_mul, hj', _root_.mul_inv_rev, div_eq_mul_inv]
    ring
  have hprod : ∏ i, a i = x j / (p' j : ℝ) * ∏ i, b i := by
    rw [← prod_erase_mul univ a (mem_univ j), ← prod_erase_mul univ b (mem_univ j),
      prod_congr rfl hab, haj]
    ring
  change (∏ i, a i) * _ = x j / (p' j : ℝ) * ((∏ i, b i) * _)
  rw [hprod, mul_assoc]

/-- The factor from raising a power is absorbed by the mass exponential. -/
private theorem mul_exp_neg_half_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-(y / 2)) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  have h₁ : (2 : ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have h₂ : y / 2 ≤ Real.exp (y / 2 - 1) := by linarith only [Real.add_one_le_exp (y / 2 - 1)]
  calc
    y = 2 * (y / 2) := by ring
    _ ≤ Real.exp 1 * Real.exp (y / 2 - 1) :=
      mul_le_mul h₁ h₂ (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, show 1 + (y / 2 - 1) = y / 2 by ring]

/-- A pointwise majorant for the raised label retains half the gap of the original label. -/
private theorem kernel_raise_le {u : Fin m → Fin (L + 1) → ℝ} {p p' : Fin m → ℕ}
    {j : Fin m} {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hj : 0 < p' j)
    (hraise : p j = p' j + 1) (heq : ∀ i, i ≠ j → p i = p' i)
    {x : Fin m → ℝ} (hx : ∀ i, 0 < x i) (hdet : 0 < lineDet u x) (hM : x j ≤ mass u x) :
    t * kernel u p t x ≤ (p' j : ℝ)⁻¹ * halfGap u p' x := by
  have hw := wgt_nonneg p' hx hdet
  obtain ⟨_, hR, hS⟩ := line_geometry hx hdet
  have hE := exp_split (show 0 ≤ gap u x from hS) hR ht.le ht₁
  rw [show gap u x + schur (lineQ u x) = mass u x from sub_add_cancel _ _] at hE
  have hExp : Real.exp (-(t * mass u x / 2)) ≤ Real.exp (-(t * x j / 2)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hM ht.le])
  have hE' := hE.trans (mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _))
  have hj' : 0 < (p' j : ℝ) := by exact_mod_cast hj
  have hhalf : 0 ≤ halfGap u p' x := mul_nonneg hw (Real.exp_nonneg _)
  unfold kernel
  rw [wgt_raise hj hraise heq, ← mul_assoc t]
  calc
    _ ≤ t * (x j / (p' j : ℝ) * wgt u p' x) *
        (Real.exp (-(1 / 2 * gap u x)) * Real.exp (-(t * x j / 2))) :=
      mul_le_mul_of_nonneg_left hE'
        (mul_nonneg ht.le (mul_nonneg (div_nonneg (hx j).le hj'.le) hw))
    _ = (t * x j * Real.exp (-(t * x j / 2))) * ((p' j : ℝ)⁻¹ * halfGap u p' x) := by
      unfold halfGap
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_exp_neg_half_le (mul_nonneg ht.le (hx j).le))
        (mul_nonneg (inv_nonneg.mpr hj'.le) hhalf)

/-- Integrating the majorant yields the bound with the sum of the powers. -/
private theorem kernel_integral_raise {u : Fin m → Fin (L + 1) → ℝ} {p p' : Fin m → ℕ}
    {j : Fin m} {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hp' : ∀ i, 0 < p' i)
    (hraise : p j = p' j + 1) (heq : ∀ i, i ≠ j → p i = p' i)
    (hdet : ∀ x ∈ orth (Fin m), 0 < lineDet u x) (hM : ∀ x ∈ orth (Fin m), x j ≤ mass u x)
    (hint : IntegrableOn (kernel u p t) (orth (Fin m)))
    (hint' : IntegrableOn (kernel u p' 0) (orth (Fin m))) :
    t * (∫ x in orth (Fin m), kernel u p t x) ≤
      (2 ^ (∑ i, p' i) / 2 ^ (2 * L) / (p' j : ℝ)) *
        ∫ x in orth (Fin m), kernel u p' 0 x := by
  obtain ⟨hhalf, hscale⟩ := integral_halfGap hdet hint'
  have h := setIntegral_mono_on (hint.const_mul t) (hhalf.const_mul (p' j : ℝ)⁻¹)
    measurableSet_orth fun x hx =>
      kernel_raise_le ht ht₁ (hp' j) hraise heq (mem_orth.mp hx) (hdet x hx) (hM x hx)
  simp only [integral_const_mul, hscale] at h
  have hs (i) : p' i = (p' i - 1) + 1 := by have := hp' i; omega
  have hpSum : (∑ i, p' i) = (∑ i, (p' i - 1)) + m := by
    calc
      _ = ∑ i, ((p' i - 1) + 1) := sum_congr rfl fun i _ => hs i
      _ = _ := by simp [sum_add_distrib]
  refine h.trans_eq ?_
  rw [hpSum, pow_add]
  simp only [div_eq_mul_inv]
  ring

/-- Raising an already positive power leaves the ordered list of selected lines unchanged. -/
private theorem selected_raise {S : Sec} {κ κ' i : ℕ} (h7 : 7 ≤ dgt κ' i)
    (hraise : dgt κ i = dgt κ' i + 1)
    (heq : ∀ j : Fin S.N, (j : ℕ) ≠ i → dgt κ j = dgt κ' j) :
    selected S κ = selected S κ' := by
  have hfun : (fun j : Fin S.N => Nat.blt 6 (dgt κ j)) =
      (fun j : Fin S.N => Nat.blt 6 (dgt κ' j)) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.blt_eq]
    by_cases hj : (j : ℕ) = i
    · rw [hj, hraise]
      omega
    · rw [heq j hj]
  simp only [selected, hfun]

/-- An unchanged line list lets both densities use the same coordinate space. -/
private theorem relabel_integral {P : Prob} {k K κ κ' : ℕ} {t : ℝ}
    (hsel : selected (P.sec k) κ = selected (P.sec k) κ')
    (h : IntegrableOn (labelKernel P k κ t) (orth (Fin (count P k κ))) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ)), labelKernel P k κ s x) t) :
    let f := emb P k κ'
    let u := P.vecs k ∘ f
    let p := fun j => dgt κ (f j) - 6
    IntegrableOn (kernel u p t) (orth (Fin (count P k κ'))) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin (count P k κ')), kernel u p s x) t := by
  let J (l : List (Fin (P.sec k).N)) : Prop :=
    let G := kernel (fun j => P.vecs k (l.get j)) (fun j => dgt κ (l.get j) - 6)
    IntegrableOn (G t) (orth (Fin l.length)) ∧
      IsLim P K κ (fun s => ∫ x in orth (Fin l.length), G s x) t
  have hJ : J (selected (P.sec k) κ) := h
  change J (selected (P.sec k) κ')
  rwa [← hsel]

/-- In the sum of powers, all lines omitted from the embedding contribute zero. -/
private theorem sum_selected_powers (S : Sec) (κ : ℕ) :
    (∑ j : Fin (selected S κ).length, (dgt κ (lineEmb S κ j) - 6)) =
      ∑ a ∈ range S.N, (dgt κ a - 6) := by
  let f := lineEmb S κ
  let p (j : Fin S.N) := dgt κ j - 6
  calc
    _ = ∑ j ∈ univ.map f, p j := (sum_map univ f p).symm
    _ = ∑ j, p j := by
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      have hnot : ¬6 < dgt κ j := fun h => by
        obtain ⟨a, ha⟩ := (selected_iff j).mpr h
        exact hj (mem_map.mpr ⟨a, mem_univ _, ha⟩)
      dsimp [p]
      omega
    _ = _ := by
      change (∑ j : Fin S.N, (dgt κ (j : ℕ) - 6)) = _
      rw [Finset.sum_fin_eq_sum_range]
      exact sum_congr rfl fun a ha => dite_eq_left (mem_range.mp ha)

/-- A label without a numerator that converges on the mass shell: the limit is not negative and
does not increase with `t`. -/
theorem antitone_shell :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ : ℕ) (e : Lab),
    Fam L secs k K D R κ → labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true → e.b = none →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) →
      AntitoneOn F (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ F t := by
  intro L secs k K D R κ e fam hl he F hF
  obtain ⟨hdet, h⟩ := shell_integral fam hl he
  exact order_of_integral_limits (T := Set.Ici 0) (fun _ ht => ht) hF hdet h

/-- The same for `t > 0` if the label does not converge on the mass shell. -/
theorem antitone_edge :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ den : ℕ) (es : List (ℕ × ℕ)),
    Fam L secs k K D R κ → edgeOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ den es = true →
    ∀ F : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) →
      AntitoneOn F (Set.Ioi 0) ∧ ∀ t : ℝ, 0 < t → 0 ≤ F t := by
  intro L secs k K D R κ den es fam hl F hF
  obtain ⟨hdet, h⟩ := edge_integral fam hl
  exact order_of_integral_limits (T := Set.Ioi 0)
    (fun t ht => (show (0 : ℝ) < t from ht).le) hF hdet h

/-- A label `κ` that does not converge on the mass shell, and the label `κ'` with the power of
one electron `i` lowered by one, which converges there: `t F t` is bounded by the value of `κ'` on
the mass shell. -/
theorem mul_le_shell :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ κ' den : ℕ) (es : List (ℕ × ℕ)) (e : Lab)
    (i : ℕ), Fam L secs k K D R κ → Fam L secs k K D R κ' →
    edgeOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ den es = true →
    labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ' e = true → e.b = none →
    i < ((⟨L, 0, -1, secs⟩ : Prob).sec k).N →
    (((⟨L, 0, -1, secs⟩ : Prob).sec k).var i).u.getD L 0 ≠ 0 →
    7 ≤ dgt κ' i → dgt κ i = dgt κ' i + 1 → (∀ a < K, a ≠ i → dgt κ a = dgt κ' a) →
    ∀ F F' : ℝ → ℝ, (∀ t : ℝ, 0 < t → IsLim ⟨L, 0, -1, secs⟩ K κ F t) →
      (∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ' F' t) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      t * F t ≤ 2 ^ (∑ a ∈ Finset.range ((⟨L, 0, -1, secs⟩ : Prob).sec k).N, (dgt κ' a - 6)) /
        2 ^ (2 * L) / (dgt κ' i - 6 : ℕ) * F' 0 := by
  intro L secs k K D R κ κ' den es e i fam fam' hedge hshell he hi hExt h7 hraise hrest
    F F' hF hF' t ht ht₁
  let P := param L secs
  let f := emb P k κ'
  let u := P.vecs k ∘ f
  let p' := powers P k κ'
  let p (a : Fin (count P k κ')) := dgt κ (f a) - 6
  let i₀ : Fin (P.sec k).N := ⟨i, hi⟩
  have hrest' (a : Fin (P.sec k).N) (ha : (a : ℕ) ≠ i) : dgt κ a = dgt κ' a := by
    have hsize : (P.sec k).N + (P.sec k).M = K := fam.hK
    exact hrest a (by have := a.isLt; omega) ha
  have hsel : selected (P.sec k) κ = selected (P.sec k) κ' := selected_raise h7 hraise hrest'
  obtain ⟨j, hj⟩ := (selected_iff (κ := κ') i₀).mpr (by change 6 < dgt κ' i; omega)
  have hval : (f j : ℕ) = i := congrArg Fin.val hj
  have hp' (a : Fin (count P k κ')) : 0 < p' a := by
    have ha := (selected_iff (κ := κ') (f a)).mp ⟨a, rfl⟩
    change 0 < dgt κ' (f a) - 6
    omega
  have hstep : p j = p' j + 1 := by
    change dgt κ (f j) - 6 = dgt κ' (f j) - 6 + 1
    rw [hval, hraise]
    omega
  have heq (a : Fin (count P k κ')) (ha : a ≠ j) : p a = p' a := by
    have hne : (f a : ℕ) ≠ i := fun h => ha (f.injective (Fin.ext (h.trans hval.symm)))
    change dgt κ (f a) - 6 = dgt κ' (f a) - 6
    rw [hrest' (f a) hne]
  have hel : IsElectron u j := by
    change (((P.sec k).var (f j)).u.getD L 0 : ℝ) ≠ 0
    rwa [hval, Int.cast_ne_zero]
  obtain ⟨_, hed⟩ := edge_integral fam hedge
  obtain ⟨hdet, hsh⟩ := shell_integral fam' hshell he
  obtain ⟨hint, hlim⟩ := relabel_integral hsel (hed t ht)
  obtain ⟨hint', hlim'⟩ := hsh 0 le_rfl
  rw [limit_eq ht.le (hF t ht) hlim, limit_eq le_rfl (hF' 0 le_rfl) hlim']
  have hbound := kernel_integral_raise ht ht₁ hp' hstep heq hdet
    (fun _ hx => electron_le_mass (mem_orth.mp hx) hel) hint hint'
  have hsum : (∑ a, p' a) = ∑ a ∈ range (P.sec k).N, (dgt κ' a - 6) :=
    sum_selected_powers (P.sec k) κ'
  have hj' : p' j = dgt κ' i - 6 := by
    change dgt κ' (f j) - 6 = _
    rw [hval]
  rw [hsum, hj'] at hbound
  exact hbound

end

end QED.FourLoop.Ends

end
