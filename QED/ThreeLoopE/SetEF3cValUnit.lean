/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValSym
public import QED.ThreeLoopE.SetEMastersPhysicalFace
public import QED.ThreeLoopE.SetEMastersPhysicalShared
import QED.DimReg.LineFaceJet
import QED.DimReg.LineFaceRelabel

/-!
# Values of the family `f3c` as line values

The value of a line family at a label with nonnegative powers is a Gamma factor times the line
value of its polynomial on the face of the positive powers
(`lineFamily_exists_isLPLineValue_face`). We deduce the two forms used for the masters: line values
on the six lines (`f3cVal_exists_lineValue`), and unit values on a face, where the direction of
convergence comes from a checked certificate (`f3cIsUnitValue_of_face`).
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.DimReg.F3cJet QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.ThreeLoopE

/-- **The value of a line family on a face** as a line value, for any direction in which the
integrals of the face converge. -/
theorem lineFamily_exists_isLPLineValue_face {N M : ℕ} (F : LineFamily N) {G : NPoly}
    (hG : F.S.G = G) (n : Fin N → ℤ) (hn : ∀ i, 0 ≤ n i) {d : ℂ} (hd : Irr d) (g : Fin M ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < n j)
    (hp : ∀ x ∈ posOrthant M, 0 < G.eval (mellinZeroExtend g x))
    (hlin : ∀ j ∉ Set.range g, ∃ t ∈ G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0)
    (w : Fin M → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin M → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) *
        G.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant M)) :
    ∃ v, IsLPLineValue (fun x => G.eval (mellinZeroExtend g x)) w h (n ∘ g) d v ∧
      F.val n d = F.activeFactor n d * v := by
  subst hG
  obtain ⟨K, σ, hg⟩ := exists_equiv_lineFaceEmb g
  have hw : lineFaceSlope g w ∘ g = w := funext fun i => lineFaceSlope_apply g w i
  obtain ⟨J, hJ, hC, hval, hfar⟩ := F.exists_mellinActiveLine_jet_none σ n hn hd
    (lineFaceSlope g w) h hh g hg ha hp hlin (lineFaceSlope_off g w)
    (by simpa only [lineFaceSlope_apply] using hbase)
  rw [hw] at hfar
  exact ⟨J 0, ⟨J, hJ, hC, rfl, hfar⟩, hval⟩

theorem lineFace_linear_witness {N M : ℕ} {G : NPoly} {q : List ℤ}
    (h : lineFaceHasLinearTerms N G q = true) (g : Fin M ↪ Fin N)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec N q j) :
    ∀ j ∉ Set.range g, ∃ t ∈ G, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range g, i ≠ j → t.1.getD i 0 = 0 := by
  intro j hj
  have hj' : ¬ 0 < q.getD j 0 := mt (ha j).2 hj
  have H := List.all_eq_true.1 h j (List.mem_range.2 j.isLt)
  simp only [decide_eq_false hj', Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at H
  obtain ⟨t, ht, ⟨h0, h1⟩, h2⟩ := H
  refine ⟨t, ht, h0, h1, fun i hi hij => ?_⟩
  rcases h2 i i.isLt with h | h | h
  · exact absurd (Fin.ext h) hij
  · exact absurd ((ha i).2 h) hi
  · exact h

/-- The value at a label with positive powers on the six lines. -/
theorem f3cVal_exists_lineValue_of_irr (A : JetFamily 6 9) (T : List (List ℤ × List ℤ))
    (hLp : A.F.Lp = 4) {G : NPoly} (hG : A.F.S.G = G) (n p : List ℤ) (hn : ∑ b, toVec 9 n b = n.sum)
    (hp : f3cPartner T (toVec 9 n) = toVec 9 p ∧ ∀ b, 0 ≤ toVec 9 p b)
    (q : Fin 6 → ℤ) (hq : ∀ i, toVec 9 p (A.g i) = q i) (hq1 : ∀ i, 1 ≤ q i)
    (w : Fin 6 → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin 6 → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) * G.eval x ^ (-(s + h * l.re)))
      (posOrthant 6)) {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    ∃ v, IsLPLineValue (fun x => G.eval x) w h q (4 - 2 * ε) v ∧
      (-1) ^ n.sum * f3cVal A T (toVec 9 n) (4 - 2 * ε) =
        Gamma ((4 - 2 * ε) / 2) * (Gamma (2 * (4 - 2 * ε) - ∑ i, (q i : ℂ)))⁻¹ *
          (∏ i, (Gamma (q i : ℂ))⁻¹) * v := by
  have he (x : Fin 6 → ℝ) : mellinZeroExtend (Function.Embedding.refl (Fin 6)) x = x :=
    funext fun i => mellinZeroExtend_apply (Function.Embedding.refl (Fin 6)) x i
  have hr (j : Fin 6) : j ∈ Set.range (Function.Embedding.refl (Fin 6)) := ⟨j, rfl⟩
  obtain ⟨v, hv, hval⟩ := lineFamily_exists_isLPLineValue_face A.F hG q
    (fun i => by have := hq1 i; omega) hd (Function.Embedding.refl _)
    (fun j => ⟨fun _ => by have := hq1 j; omega, fun _ => hr j⟩)
    (fun x hx => by rw [he, ← hG]; exact A.F.pos x hx) (fun j hj => absurd (hr j) hj) w h hh
    (by simpa only [he] using hbase)
  refine ⟨v, by simpa only [he] using show IsLPLineValue _ w h q _ v from hv, ?_⟩
  rw [← hn, f3cVal_of_nonneg hp.1 hp.2,
    show toVec 9 p ∘ A.g = q from funext hq, hval, LineFamily.activeFactor, hLp]
  simp only [fun i => max_eq_right (hq1 i)]
  rw [show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring]

theorem f3cVal_exists_lineValue (A : JetFamily 6 9) (T : List (List ℤ × List ℤ))
    (hLp : A.F.Lp = 4) {G : NPoly} (hG : A.F.S.G = G) (n p : List ℤ) (hn : ∑ b, toVec 9 n b = n.sum)
    (hp : f3cPartner T (toVec 9 n) = toVec 9 p ∧ ∀ b, 0 ≤ toVec 9 p b)
    (q : Fin 6 → ℤ) (hq : ∀ i, toVec 9 p (A.g i) = q i) (hq1 : ∀ i, 1 ≤ q i)
    (w : Fin 6 → ℕ) (h : ℕ) (hh : 0 < h)
    (hbase : ∀ (c : Fin 6 → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) * G.eval x ^ (-(s + h * l.re)))
      (posOrthant 6)) {ε : ℂ} (him : ε.im ≠ 0) :
    ∃ v, IsLPLineValue (fun x => G.eval x) w h q (4 - 2 * ε) v ∧
      (-1) ^ n.sum * f3cVal A T (toVec 9 n) (4 - 2 * ε) =
        Gamma ((4 - 2 * ε) / 2) * (Gamma (2 * (4 - 2 * ε) - ∑ i, (q i : ℂ)))⁻¹ *
          (∏ i, (Gamma (q i : ℂ))⁻¹) * v :=
  f3cVal_exists_lineValue_of_irr A T hLp hG n p hn hp q hq hq1 w h hh hbase
    (irr_four_sub_two_mul him)

/-- **A unit value from a face of the six lines.** The label `n` has the representative `p`, with
powers `q` on the six lines, `g` lists the lines present and `B` certifies the convergence. -/
theorem f3cIsUnitValue_of_face_of_irr {M : ℕ} (A : JetFamily 6 9) (T : List (List ℤ × List ℤ))
    (hLp : A.F.Lp = 4) {G : NPoly} (hG : A.F.S.G = G) (n p : List ℤ) (hn : ∑ b, toVec 9 n b = n.sum)
    (hp : f3cPartner T (toVec 9 n) = toVec 9 p ∧ ∀ b, 0 ≤ toVec 9 p b)
    (q : List ℤ) (hq : ∀ i, toVec 9 p (A.g i) = toVec 6 q i) (g : Fin M ↪ Fin 6)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec 6 q j)
    (h1 : (∀ i, toVec 6 q (g i) = 1) ∧ (∀ i, 0 ≤ toVec 6 q i) ∧ ∀ i, max 1 (toVec 6 q i) = 1)
    (hsum : ∑ i, toVec 6 q i = M) (B : List (ℕ × List ℤ))
    (hB : lineFaceBasisOk 6 G (lineFaceActive 6 q) B = true)
    (hlin : lineFaceHasLinearTerms 6 G q = true) {P : (Fin M → ℝ) → ℝ}
    (hP : ∀ x, G.eval (mellinZeroExtend g x) = P x) {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    F3cIsUnitValue P (f3cVal A T) n ε := by
  have hact (i : Fin 6) : i.val ∈ lineFaceActive 6 q ↔ i ∈ Set.range g := by
    rw [ha]
    simp only [lineFaceActive, List.mem_filter, List.mem_range, i.isLt, true_and,
      decide_eq_true_eq]
    rfl
  let w (i : Fin M) := lineFaceBasisSlope G B (g i)
  have hbase (c : Fin M → ℝ) (s : ℝ) : ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) *
        G.eval (mellinZeroExtend g x) ^ (-(s + (lineFaceBasisDim 6 B : ℝ) * l.re)))
      (posOrthant M) :=
    eventually_integrableOn_of_lineFaceBasis G _ B hB g hact (mellinZeroExtend g)
      (measurable_mellinZeroExtend g)
      (fun x hx => mellinZeroExtend_nonneg g fun i => (mem_posOrthant.1 hx i).le)
      (fun x i => mellinZeroExtend_apply g x i) c s
  obtain ⟨v, hv, hval⟩ := lineFamily_exists_isLPLineValue_face A.F hG (toVec 6 q) h1.2.1
    hd g ha (lineFaceBasis_eval_pos hB g hact)
    (lineFace_linear_witness hlin g ha) w _ (lineFaceBasisDim_pos hB) hbase
  rw [show toVec 6 q ∘ g = fun _ => 1 from funext h1.1] at hv
  simp only [hP] at hv hbase
  refine ⟨w, _, v, lineFaceBasisDim_pos hB, hbase, hv, ?_⟩
  have hs : ∑ i, (toVec 6 q i : ℂ) = M := by exact_mod_cast hsum
  change (-1) ^ n.sum * f3cVal A T (toVec 9 n) (4 - 2 * ε) = _
  rw [← hn, f3cVal_of_nonneg hp.1 hp.2,
    show toVec 9 p ∘ A.g = toVec 6 q from funext hq, hval, LineFamily.activeFactor, hLp, hs]
  simp only [h1.2.2, Int.cast_one, Gamma_one, inv_one, Finset.prod_const_one, mul_one]
  rw [show ((4 : ℕ) : ℂ) * (4 - 2 * ε) / 2 = 2 * (4 - 2 * ε) by push_cast; ring,
    div_eq_mul_inv (Gamma _)]

theorem f3cIsUnitValue_of_face {M : ℕ} (A : JetFamily 6 9) (T : List (List ℤ × List ℤ))
    (hLp : A.F.Lp = 4) {G : NPoly} (hG : A.F.S.G = G) (n p : List ℤ) (hn : ∑ b, toVec 9 n b = n.sum)
    (hp : f3cPartner T (toVec 9 n) = toVec 9 p ∧ ∀ b, 0 ≤ toVec 9 p b)
    (q : List ℤ) (hq : ∀ i, toVec 9 p (A.g i) = toVec 6 q i) (g : Fin M ↪ Fin 6)
    (ha : ∀ j, j ∈ Set.range g ↔ 0 < toVec 6 q j)
    (h1 : (∀ i, toVec 6 q (g i) = 1) ∧ (∀ i, 0 ≤ toVec 6 q i) ∧ ∀ i, max 1 (toVec 6 q i) = 1)
    (hsum : ∑ i, toVec 6 q i = M) (B : List (ℕ × List ℤ))
    (hB : lineFaceBasisOk 6 G (lineFaceActive 6 q) B = true)
    (hlin : lineFaceHasLinearTerms 6 G q = true) {P : (Fin M → ℝ) → ℝ}
    (hP : ∀ x, G.eval (mellinZeroExtend g x) = P x) {ε : ℂ} (him : ε.im ≠ 0) :
    F3cIsUnitValue P (f3cVal A T) n ε :=
  f3cIsUnitValue_of_face_of_irr A T hLp hG n p hn hp q hq g ha h1 hsum B hB hlin hP
    (irr_four_sub_two_mul him)

end QED.ThreeLoopE
