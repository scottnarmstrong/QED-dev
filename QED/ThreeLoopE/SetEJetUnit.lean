/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCert
public import QED.ThreeLoopE.SetEF3cValUnit

/-!
# Unit values from a jet family with any number of lines

`certVal_isUnitValue_of_irr`: at a label `m` with unit powers on some lines of the face and zero
elsewhere, the value of a jet family is the Lee–Pomeransky integral over these lines, in the form
`F3cIsUnitValue` in which the masters are identified. The label `n` of `f3c` only fixes the sign.
`certVal_exists_unitLine` is the same statement for any number of loops, without `f3c`.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.F3cJet QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.ThreeLoopE

/-- **A unit value from a face, for any number of loops.** The label `m` has powers `q` on the lines
of the family, `g` lists the lines present and `B` certifies the convergence. -/
theorem certVal_exists_unitLine {M N K : ℕ} (A : JetFamily N K) {G : NPoly} (hG : A.F.S.G = G)
    (m : List ℤ) (hm : ∀ b, 0 ≤ toVec K m b) (q : List ℤ)
    (hq : ∀ i, toVec K m (A.g i) = toVec N q i) (g : Fin M ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec N q j)
    (h1 : (∀ i, toVec N q (g i) = 1) ∧ (∀ i, 0 ≤ toVec N q i) ∧ ∀ i, max 1 (toVec N q i) = 1)
    (hsum : ∑ i, toVec N q i = M) (B : List (ℕ × List ℤ))
    (hB : lineFaceBasisOk N G (lineFaceActive N q) B = true)
    (hlin : lineFaceHasLinearTerms N G q = true) {P : (Fin M → ℝ) → ℝ}
    (hP : ∀ x, G.eval (mellinZeroExtend g x) = P x) {d : ℂ} (hd : Irr d) :
    ∃ (w : Fin M → ℕ) (h : ℕ) (v : ℂ), 0 < h ∧
      (∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
        (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) * P x ^ (-(s + h * l.re)))
        (posOrthant M)) ∧
      IsLPLineValue P w h (fun _ => 1) d v ∧
      (-1) ^ (∑ b, toVec K m b) * A.certVal (toVec K m) d =
        Gamma (d / 2) / Gamma (A.F.Lp * d / 2 - M) * v := by
  have hact (i : Fin N) : i.val ∈ lineFaceActive N q ↔ i ∈ Set.range g := by
    rw [ha]
    simp only [lineFaceActive, List.mem_filter, List.mem_range, i.isLt, true_and,
      decide_eq_true_eq]
    rfl
  let w (i : Fin M) := lineFaceBasisSlope G B (g i)
  have hbase (c : Fin M → ℝ) (s : ℝ) : ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) *
        G.eval (mellinZeroExtend g x) ^ (-(s + (lineFaceBasisDim N B : ℝ) * l.re)))
      (posOrthant M) :=
    eventually_integrableOn_of_lineFaceBasis G _ B hB g hact (mellinZeroExtend g)
      (measurable_mellinZeroExtend g)
      (fun x hx => mellinZeroExtend_nonneg g fun i => (mem_posOrthant.1 hx i).le)
      (fun x i => mellinZeroExtend_apply g x i) c s
  obtain ⟨v, hv, hval⟩ := lineFamily_exists_isLPLineValue_face A.F hG (toVec N q) h1.2.1
    hd g ha (lineFaceBasis_eval_pos hB g hact)
    (lineFace_linear_witness hlin g ha) w _ (lineFaceBasisDim_pos hB) hbase
  rw [show toVec N q ∘ g = fun _ => 1 from funext h1.1] at hv
  simp only [hP] at hv hbase
  refine ⟨w, _, v, lineFaceBasisDim_pos hB, hbase, hv, ?_⟩
  have hs : ∑ i, (toVec N q i : ℂ) = M := by exact_mod_cast hsum
  rw [A.certVal_of_nonneg hm, show toVec K m ∘ A.g = toVec N q from funext hq, hval,
    LineFamily.activeFactor, hs]
  simp only [h1.2.2, Int.cast_one, Gamma_one, inv_one, Finset.prod_const_one, mul_one]
  rw [div_eq_mul_inv (Gamma _)]

/-- **A unit value from a face**, in the form of the masters of `f3c`. -/
theorem certVal_isUnitValue_of_irr {M N : ℕ} (A : JetFamily N 9) (hLp : A.F.Lp = 4) {G : NPoly}
    (hG : A.F.S.G = G) (n m : List ℤ) (hm : ∑ b, toVec 9 m b = n.sum ∧ ∀ b, 0 ≤ toVec 9 m b)
    (q : List ℤ) (hq : ∀ i, toVec 9 m (A.g i) = toVec N q i) (g : Fin M ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec N q j)
    (h1 : (∀ i, toVec N q (g i) = 1) ∧ (∀ i, 0 ≤ toVec N q i) ∧ ∀ i, max 1 (toVec N q i) = 1)
    (hsum : ∑ i, toVec N q i = M) (B : List (ℕ × List ℤ))
    (hB : lineFaceBasisOk N G (lineFaceActive N q) B = true)
    (hlin : lineFaceHasLinearTerms N G q = true) {P : (Fin M → ℝ) → ℝ}
    (hP : ∀ x, G.eval (mellinZeroExtend g x) = P x) {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue P (fun _ d => A.certVal (toVec 9 m) d) n ε := by
  obtain ⟨w, h, v, hh, hbase, hv, he⟩ :=
    certVal_exists_unitLine A hG m hm.2 q hq g ha h1 hsum B hB hlin hP hd
  refine ⟨w, h, v, hh, hbase, hv, ?_⟩
  rw [← hm.1, he, hLp, show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring]

/-- **A line value on six lines**, in the form of the masters `I₆` and `I₇` of `f3c`: `g` lists the
six lines with power one. -/
theorem certVal_isLineValue_of_irr {N : ℕ} (S : SetESixLine) (A : JetFamily N 9)
    (hLp : A.F.Lp = 4) {G : NPoly} (hG : A.F.S.G = G) (n m : List ℤ)
    (hm : ∑ b, toVec 9 m b = n.sum ∧ ∀ b, 0 ≤ toVec 9 m b) (q : List ℤ)
    (hq : ∀ i, toVec 9 m (A.g i) = toVec N q i) (g : Fin 6 ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec N q j)
    (h1 : (∀ i, toVec N q (g i) = 1) ∧ (∀ i, 0 ≤ toVec N q i) ∧ ∀ i, max 1 (toVec N q i) = 1)
    (hsum : ∑ i, toVec N q i = 6) (hlin : lineFaceHasLinearTerms N G q = true)
    (hP : ∀ x, G.eval (mellinZeroExtend g x) = S.G.eval x) {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsLineValue S false (fun _ d => A.certVal (toVec 9 m) d) n ε := by
  obtain ⟨v, hv, hval⟩ := lineFamily_exists_isLPLineValue_face A.F hG (toVec N q) h1.2.1 hd g ha
    (fun x hx => (hP x).symm ▸ S.eval_pos hx) (lineFace_linear_witness hlin g ha) S.w S.h
    S.one_le_h (by simpa only [hP] using S.eventually_integrableOn_line)
  simp only [hP] at hv
  refine ⟨v, S.isLineValue_of_lp ?_, ?_⟩
  · rw [show S.label false = toVec N q ∘ g from funext fun i => (h1.1 i).symm]
    exact hv
  have hs : ∑ i, (toVec N q i : ℂ) = 6 := by exact_mod_cast hsum
  rw [← hm.1, A.certVal_of_nonneg hm.2,
    show toVec 9 m ∘ A.g = toVec N q from funext hq, hval, LineFamily.activeFactor, hLp, hs]
  simp only [h1.2.2, Int.cast_one, Gamma_one, inv_one, Finset.prod_const_one, mul_one]
  rw [show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring,
    ite_eq_right Bool.false_ne_true, div_eq_mul_inv (Gamma _)]

end QED.ThreeLoopE
