/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFrame
public import QED.FourLoop.SetOneD.ElectronSubtract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint measurability, and the parts of the density

`measurableStatement`: the integrands of the subtracted loops with two photons are measurable in
the external momentum and all parameters together. `splitStatement`: the density of the polarization
is the subtracted part with two photons plus the subtracted mass counterterms.
-/

@[expose] public section

open MeasureTheory QED.WickModel QED.OrderNine QED.PowerCounting QED.Numerical.Level
open QED.FourLoop.Nested (quadrant)
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Measurability -/

section General

variable {A : Type} [MeasurableSpace A] {r : A → ℝ} {q : Fin 4 → A → ℝ}

theorem curve_measurable (hr : Measurable r) (hq : ∀ k, Measurable (q k)) :
    Measurable fun p : ℝ × A => expCurve (r p.2) (fun k => q k p.2) (p.1 ^ 2) := by
  have h (k) : Measurable fun p : ℝ × A => q k p.2 := (hq k).comp measurable_snd
  have h0 : Measurable fun p : ℝ × A => r p.2 := hr.comp measurable_snd
  unfold expCurve
  fun_prop

theorem slope_measurable (hr : Measurable r) (hq : ∀ k, Measurable (q k)) :
    Measurable fun a => expSlope (r a) (fun k => q k a) := by
  unfold expSlope
  fun_prop

theorem rest_measurable (hr : Measurable r) (hq : ∀ k, Measurable (q k)) :
    Measurable fun p : ℝ × A => expRest (r p.2) (fun k => q k p.2) (p.1 ^ 2) := by
  have h (k) : Measurable fun p : ℝ × A => q k p.2 := (hq k).comp measurable_snd
  have h0 : Measurable fun p : ℝ × A => r p.2 := hr.comp measurable_snd
  unfold expRest
  fun_prop

theorem pairCoeff_measurable {c : A → Fin 9 → Fin 9 → ℝ} {m : A → Fin 9 → ℝ}
    (hc : ∀ i j, Measurable fun a => c a i j) (hm : ∀ i, Measurable fun a => m a i)
    (P : List (Fin 9 × Fin 9)) (k : Fin 4) : Measurable fun a => pairCoeff (c a) (m a) P k := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] => fin_cases k <;> simp [pairCoeff] <;> fun_prop
  | [p, q] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> fun_prop
  | [p, q, s] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean, circle, chain] <;> fun_prop
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

end General

section Word

variable (l : List (Letter 2))

theorem param_cont (i : Fin 9) :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => lineParam p.1 p.2 i := by
  fin_cases i <;> simp [lineParam] <;> fun_prop

theorem matrix_cont :
    Continuous fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => gMat (lineRow l) (lineParam p.1 p.2) := by
  refine continuous_matrix fun a b => ?_
  simp only [gMat, Matrix.of_apply]
  exact continuous_finsetSum _ fun i _ => (param_cont i).mul continuous_const

theorem vector_cont : Continuous fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
    gVec (lineRow l) (lineExt l) (lineParam p.1 p.2) := by
  refine continuous_pi fun a => ?_
  simp only [gVec]
  exact continuous_finsetSum _ fun i _ => (param_cont i).mul continuous_const

theorem det_measurable : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
    gU (lineRow l) (lineParam p.1 p.2) := (matrix_cont l).matrix_det.measurable

theorem wordRate_measurable :
    Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => wordRate l p.1 p.2 := by
  have hF : Continuous fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
      gF (lineRow l) (lineExt l) (lineParam p.1 p.2) :=
    (vector_cont l).dotProduct ((matrix_cont l).matrix_adjugate.matrix_mulVec (vector_cont l))
  unfold wordRate rad
  exact (continuous_finsetSum _ fun i _ => (param_cont i).mul continuous_const).measurable.sub
    (hF.measurable.div (det_measurable l))

theorem cov_measurable (i j : Fin 9) : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
    cov (lineRow l) (lineParam p.1 p.2) i j := by
  have h (a b : Fin 3) : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
      gC (lineRow l) (lineParam p.1 p.2) a b :=
    ((matrix_cont l).matrix_adjugate.matrix_elem a b).measurable.div
      ((det_measurable l).const_mul 2)
  unfold cov
  fun_prop

theorem mean_measurable (i : Fin 9) : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
    mean (lineRow l) (lineExt l) (lineParam p.1 p.2) i := by
  have h (a : Fin 3) : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
      gS (lineRow l) (lineExt l) (lineParam p.1 p.2) a :=
    ((continuous_apply a).comp
      ((matrix_cont l).matrix_adjugate.matrix_mulVec (vector_cont l))).measurable.div
        (det_measurable l)
  unfold mean
  fun_prop

theorem wordCoeff_measurable (k : Fin 4) :
    Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => wordCoeff l p.1 p.2 k := by
  have hT : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
      tableSum l fun P => pairCoeff (cov (lineRow l) (lineParam p.1 p.2))
        (mean (lineRow l) (lineExt l) (lineParam p.1 p.2)) P k := by
    unfold tableSum
    induction traceTable l with
    | nil => simp
    | cons r T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((pairCoeff_measurable (cov_measurable l) (mean_measurable l) r.2 k).const_mul _).add ih
  have hU := det_measurable l
  unfold wordCoeff
  refine Measurable.mul ?_ hT
  exact (hU.inv.pow_const 2).mul (by fun_prop)

theorem wordSlope_measurable :
    Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => wordSlope l p.1 p.2 :=
  slope_measurable (r := fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => wordRate l p.1 p.2)
    (q := fun k p => wordCoeff l p.1 p.2 k) (wordRate_measurable l) (wordCoeff_measurable l)

theorem wordRest_measurable : Measurable fun p : ℝ × (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
    wordRest l p.2.1 (p.1 ^ 2) p.2.2 :=
  rest_measurable (r := fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) => wordRate l p.1 p.2)
    (q := fun k p => wordCoeff l p.1 p.2 k) (wordRate_measurable l) (wordCoeff_measurable l)

end Word

/-- **Joint measurability in the photon parameters, the electron parameters and the external
momentum.** -/
theorem measurableStatement : MeasurableStatement := by
  refine ⟨fun A _ r q hr hq =>
    ⟨curve_measurable hr hq, slope_measurable hr hq, rest_measurable hr hq⟩, fun X => ⟨?_, ?_⟩⟩
  · unfold twoSlope
    refine Finset.measurable_fun_sum _ fun f _ => Measurable.const_mul (Measurable.const_mul
      (Finset.measurable_fun_sum _ fun l _ => ?_) _) _
    have hg : Measurable fun p : (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
        ((fun j => relMass X f ^ 2 * p.1 j, p.2) : (Fin 2 → ℝ) × (Fin 6 → ℝ)) := by fun_prop
    have h := (wordSlope_measurable l).comp hg
    simpa only [Function.comp_def] using h
  · unfold twoRest
    refine Finset.measurable_fun_sum _ fun f _ => Measurable.const_mul (Measurable.const_mul
      (Finset.measurable_fun_sum _ fun l _ => ?_) _) _
    have hg : Measurable fun p : ℝ × (Fin 2 → ℝ) × (Fin 6 → ℝ) =>
        ((p.1 / relMass X f, fun j => relMass X f ^ 2 * p.2.1 j, p.2.2) :
          ℝ × (Fin 2 → ℝ) × (Fin 6 → ℝ)) := by fun_prop
    have h := (wordRest_measurable l).comp hg
    simpa only [Function.comp_def] using h

/-! ### The parts of the density -/

/-- **The density as the part with two photons and the mass counterterms**, each subtracted by
itself. -/
theorem splitStatement : SplitStatement := by
  intro X hX t ht s hs
  have h2 : ∀ i, 0 < (![t.1, t.2] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨ht.1, ht.2⟩
  have h1 {a : ℝ} (ha : 0 < a) : ∀ i, 0 < (![a] : Fin 1 → ℝ) i := Fin.forall_fin_one.mpr ha
  have h0 : ∀ i, 0 < (![] : Fin 0 → ℝ) i := fun i => i.elim0
  have jet {n r : ℕ} (h : (n, r) ∈ [(2, 0), (1, 1), (0, 1), (0, 2)]) {t : Fin n → ℝ}
      (ht : ∀ i, 0 < t i) : Jet (loopTensor X n r t) (iteratedDeriv 2 (loopTensor X n r t) 0) := by
    obtain ⟨c, hc⟩ := tensor_jet hX 2 h ht
    have e : loopTensorAt 2 X n r t = loopTensor X n r t :=
      funext fun κ => loopTensorAt_two _ _ _ _ _
    rw [e] at hc
    rwa [hc.second]
  have j2 := jet (n := 2) (r := 0) (by simp) h2
  have ja := jet (n := 1) (r := 1) (by simp) (h1 ht.2)
  have jb := jet (n := 1) (r := 1) (by simp) (h1 ht.1)
  have jc := jet (n := 0) (r := 1) (by simp) h0
  have jd := jet (n := 0) (r := 2) (by simp) h0
  have key := (((j2.add (((ja.const_mul (massOne t.1)).add (jb.const_mul (massOne t.2))).const_mul
    (1 / 2))).add (jc.const_mul ((massTwo t.1 t.2 + massTwo t.2 t.1) / 2))).add
      (jd.const_mul (massOne t.1 * massOne t.2))).congr (g := tensorDensity X t)
        (Filter.Eventually.of_forall fun κ => by rw [tensorDensity]; ring)
  have hr := ((subtractedStatement X hX _ h2).2.2 √s).2
  rw [Real.sq_sqrt hs.le] at hr
  rw [loopDensity, key.second, ← hr, tensorDensity]
  simp only [subtracted]
  field_simp
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
