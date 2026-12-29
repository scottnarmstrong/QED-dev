/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.Family
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Labels that do not depend on the external momentum

* `shiftOk`: a shift of the loop momenta removes the external momentum from the lines of a label;
* `exists_const_of_shift`: **the limit of such a label for `d → 4` is a constant**.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopA
open QED.Algebra.CompactCert (dgt idx)
open QED.FourLoop.SetThree.Num (toFour)
open QED.DimReg.GaussCert hiding lineQ wgt labOk

namespace QED.FourLoop.Ends

noncomputable section

/-- The shift of the loop momenta by `c` removes the external momentum from all lines with a
positive power. -/
def shiftOk (S : Sec) (L κ : ℕ) (c : List ℤ) : Bool :=
  (List.range S.N).all fun i => Nat.ble (dgt κ i) 6 ||
    decide (((List.range L).map fun j => c.getD j 0 * (S.var i).u.getD j 0).sum +
      (S.var i).u.getD L 0 = 0)

/-- The checked label without a numerator tends to its integral in dimension four. -/
theorem checked_limit (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ : ℕ)
    (e : Lab)
    (fam : Fam L secs k K D R κ)
    (hl : labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true) (hb : e.b = none) :
    let P : Prob := ⟨L, 0, -1, secs⟩
    let f := lineEmb (P.sec k) κ
    let p := fun i => dgt κ (f i) - 6
    ∀ t : ℝ, 0 ≤ t → IsLim P K κ
      (fun s => ∫ x in orth _, labDens P k f p none 4 (1 - s) x) t := by
  intro P f p t ht
  let P₀ : Prob := ⟨L, -1, 0, secs⟩
  let c := e.cert (P.sec k) L κ
  have hcheck := hl
  simp only [labOk, Bool.and_eq_true] at hcheck
  have hc : c.ok L R = true := hcheck.2
  have hn : numOk (P.sec k) L κ e = true := hcheck.1.2
  simp only [numOk, hb, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at hn
  have hd (i : Fin ((P.sec k).N + (P.sec k).M)) (hi : (P.sec k).N ≤ (i : ℕ)) :
      dgt κ i = 6 := by
    have h := hn.2 ((i : ℕ) - (P.sec k).N) (by have := i.isLt; omega)
    rwa [Nat.add_sub_of_le hi] at h
  have hil : IsLab P k f p none (idx _ κ) :=
    integral_label (P := P) hl (by simp) (by simpa using hd)
  have hden : 0 < c.den := by
    simp only [Cert.ok, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1
  have hm : ∀ a ∈ c.cs, ∃ i, a.2.testBit (f i) = true :=
    fun _ ha => (cert_circuit hc ha).2
  have hconv := checked_conv (P := P₀) fam.rank hl hc
  have hbase := base_of_choices (P := P₀) hm hconv
  have hpow (i : Fin (selected (P.sec k) κ).length) :
      (c.ls.map (·.nu)).getD i 0 = c.den * p i := by
    dsimp only [c]
    rw [cert_lines, List.map_ofFn, getD_ofFn]
    rfl
  obtain ⟨δ, hδ, g, hg, hbound⟩ := exists_label_bound L secs k _ D f p none c
    (masks e.cv) (masks e.cw) (2 - (1 - t)) fam.shell
    (fun i => fam.b ((P.sec k).lines i)) hden hil.one_le hpow rfl
    (fun i => (checked_line hl (f i)).2) (by simp [NumOk, masks, hn.1.1, hn.1.2]) hm hconv
  have hlim := tendsto_val P k _ f p none (idx _ κ) (Set.Iic 1) (1 - t) g toFour
    hil (sub_le_self _ ht) (fun d z hi _ hz => fam.fine d z hi hz) hbase hg
    (eventually_bounded hδ hbound) inferInstance nhdsWithin_le_nhds toFour_irr
  simpa only [IsLim, Prob.packVal_eq (show (P.sec k).K = K from fam.hK) fam.hk] using hlim.2

/-- A shift that kills all the linear forms gives a nonzero kernel vector for their matrix. -/
theorem schur_eq_zero_of_shift {L m : ℕ} (u : Fin m → Fin (L + 1) → ℝ)
    (x : Fin m → ℝ) (c : Fin L → ℝ)
    (hc : ∀ i, QED.DimReg.loopVec (u i) ⬝ᵥ c + u i (Fin.last L) = 0)
    (hdet : (loopBlock (lineQ u x)).det ≠ 0) : schur (lineQ u x) = 0 := by
  let v : Fin (L + 1) → ℝ := Fin.snoc c 1
  have hv : v ≠ 0 := by
    intro h
    have hlast := congrFun h (Fin.last L)
    simp [v] at hlast
  have hQ : (lineQ u x).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [lineQ, Matrix.sum_mulVec]
    refine sum_eq_zero fun i _ => ?_
    have h : u i ⬝ᵥ v = 0 := by
      simpa [v, dotProduct, Fin.sum_univ_castSucc, QED.DimReg.loopVec] using hc i
    rw [smul_mulVec, vecMulVec_mulVec, h]
    simp
  have he := QED.DimReg.det_loopBlock_mul_schur (QED.DimReg.isSymm_sum_vecMulVec u x) hdet
  change (loopBlock (lineQ u x)).det * schur (lineQ u x) = (lineQ u x).det at he
  rw [hQ] at he
  exact (mul_eq_zero.mp he).resolve_left hdet

/-- Decode the shift on each line whose packed power is positive. -/
theorem selected_shift {P : Prob} {k κ : ℕ} {c : List ℤ}
    (h : shiftOk (P.sec k) P.L κ c = true) :
    let u := P.vecs k ∘ lineEmb (P.sec k) κ
    ∀ i, QED.DimReg.loopVec (u i) ⬝ᵥ (fun j => (c.getD j 0 : ℝ)) +
      u i (Fin.last P.L) = 0 := by
  intro u i
  let f := lineEmb (P.sec k) κ
  have hi := (selected_iff (f i)).mp ⟨i, rfl⟩
  have h' := List.all_eq_true.mp h (f i) (List.mem_range.mpr (f i).isLt)
  simp only [Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · exact (not_le_of_gt hi h').elim
  · rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map,
      List.sum_ofFn] at h'
    have hr := congrArg (fun a : ℤ => (a : ℝ)) h'
    push_cast at hr
    simpa only [u, f, Function.comp_apply, Prob.vecs, Var.vec, dotProduct, QED.DimReg.loopVec,
      Fin.val_castSucc, Fin.val_last, Int.cast_mul, mul_comm] using hr

/-- The dimension-four density of a checked label has the weight and mass of its selected lines. -/
theorem checked_density {L : ℕ} {secs : List Sec} {k K : ℕ} {D : ℤ}
    {R κ : ℕ} {e : Lab}
    (fam : Fam L secs k K D R κ)
    (hl : labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true) :
    let P : Prob := ⟨L, 0, -1, secs⟩
    ∀ {m : ℕ} (f : Fin m ↪ Fin (P.sec k).N) (p : Fin m → ℕ) (t : ℝ) (x : Fin m → ℝ),
      (∀ i, 0 < x i) →
      let u := P.vecs k ∘ f
      labDens P k f p none 4 (1 - t) x = wgt u p x *
        Real.exp (-(mass u x - schur (lineQ u x)) - t * schur (lineQ u x)) := by
  intro P m f p t x hx
  exact (labDens_eq P k m f p t x rfl rfl hx (fun i => fam.shell.shell.line (f i))
    (fun i => ⟨fam.b ((P.sec k).lines (f i)), (checked_line hl (f i)).2⟩)).1

/-- A label without a numerator whose external momentum can be shifted away does not depend on
the external square. -/
theorem exists_const_of_shift :
  ∀ (L : ℕ) (secs : List Sec) (k K : ℕ) (D : ℤ) (R κ : ℕ) (e : Lab) (c : List ℤ),
    Fam L secs k K D R κ → labOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L R κ e = true → e.b = none →
    shiftOk ((⟨L, 0, -1, secs⟩ : Prob).sec k) L κ c = true →
    ∃ A : ℝ, ∀ t : ℝ, 0 ≤ t → IsLim ⟨L, 0, -1, secs⟩ K κ (fun _ => A) t := by
  intro L secs k K D R κ e c fam hl hb hs
  let P : Prob := ⟨L, 0, -1, secs⟩
  let f := lineEmb (P.sec k) κ
  let p := fun i => dgt κ (f i) - 6
  let u := P.vecs k ∘ f
  refine ⟨∫ x in orth _, labDens P k f p none 4 (1 - 0) x, fun t ht => ?_⟩
  have hlim := checked_limit L secs k K D R κ e fam hl hb t ht
  have he : (∫ x in orth _, labDens P k f p none 4 (1 - t) x) =
      ∫ x in orth _, labDens P k f p none 4 (1 - 0) x := by
    refine setIntegral_congr_fun measurableSet_orth fun x hx => ?_
    rw [checked_density fam hl f p t x (mem_orth.mp hx),
      checked_density fam hl f p 0 x (mem_orth.mp hx)]
    change wgt u p x * Real.exp (-(mass u x - schur (lineQ u x)) - t * schur (lineQ u x)) =
      wgt u p x * Real.exp (-(mass u x - schur (lineQ u x)) - 0 * schur (lineQ u x))
    by_cases hdet : (loopBlock (lineQ u x)).det = 0
    · have hw : wgt u p x = 0 := by
        rw [wgt, hdet, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), mul_zero]
      simp only [hw, zero_mul]
    · have hQ := schur_eq_zero_of_shift u x (fun j => (c.getD j 0 : ℝ))
        (selected_shift (P := P) hs) hdet
      simp only [hQ, mul_zero, sub_zero]
  unfold IsLim at hlim ⊢
  rw [← he]
  exact hlim

end

end QED.FourLoop.Ends

end
