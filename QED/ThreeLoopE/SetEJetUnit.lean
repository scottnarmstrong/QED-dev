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
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.F3cJet QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.ThreeLoopE

/-- **A unit value from a face.** The label `m` has powers `q` on the lines of the family, `g`
lists the lines present and `B` certifies the convergence. -/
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
  rw [← hm.1, A.certVal_of_nonneg hm.2,
    show toVec 9 m ∘ A.g = toVec N q from funext hq, hval, LineFamily.activeFactor, hLp, hs]
  simp only [h1.2.2, Int.cast_one, Gamma_one, inv_one, Finset.prod_const_one, mul_one]
  rw [show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring,
    div_eq_mul_inv (Gamma _)]

end QED.ThreeLoopE
