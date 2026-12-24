/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtDens

/-!
# Integrability of the counterterm density against the regulator: reduction to the factors

`ctReg μ M x = exp (-μ² x) - exp (-M² x)` is the regulator of one photon. `integrableOn_ctDens`: if
every one-loop factor at `d = 4` is integrable against `ctReg` and every two-loop factor against the
product of two of them, then `ctDens 4` is integrable against `setERegulator`.
**Conditional** on `CtOneInt` and `CtTwoInt`.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE.SetEShp

namespace QED.ThreeLoopE

/-- The regulator of one photon, in units of the electron mass. -/
noncomputable def ctReg (μ M x : ℝ) : ℝ := Real.exp (-(μ ^ 2 * x)) - Real.exp (-(M ^ 2 * x))

/-- **Hypothesis.** The one-loop factor `g` is integrable against the regulator. -/
def CtOneInt (μ M : ℝ) (g : ℝ → ℂ) : Prop := IntegrableOn (fun x => (ctReg μ M x : ℂ) * g x) (Ioi 0)

/-- **Hypothesis.** The two-loop factor `g` is integrable against the regulators of its photons. -/
def CtTwoInt (μ M : ℝ) (g : ℝ → ℝ → ℂ) : Prop :=
  IntegrableOn (fun p : ℝ × ℝ => ((ctReg μ M p.1 : ℂ) * ctReg μ M p.2) * g p.1 p.2)
    (Ioi 0 ×ˢ Ioi 0)

theorem setERegulator_univ (m mγ Λ : ℝ) (a : Fin 3 → ℝ) : setERegulator Finset.univ m (mγ, Λ) a =
    ctReg (mγ / m) (Λ / m) (a 0) * ctReg (mγ / m) (Λ / m) (a 1) * ctReg (mγ / m) (Λ / m) (a 2) := by
  simp [setERegulator, ctReg, Fin.prod_univ_three]

private theorem orth_split (i : Fin 3) : orth (Fin 3) =
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' (Ioi 0 ×ˢ orth (Fin 2)) := by
  ext a
  simp only [mem_orth, mem_preimage, mem_prod, mem_Ioi]
  exact Fin.forall_iff_succAbove i

private theorem orth_two :
    orth (Fin 2) = MeasurableEquiv.finTwoArrow ⁻¹' (Ioi (0 : ℝ) ×ˢ Ioi 0) := by
  ext x; simp [mem_orth, Fin.forall_fin_two]

/-- A product of functions of one and of the two other variables. -/
private theorem integrableOn_split (i : Fin 3) {f : ℝ → ℂ} {g : ℝ × ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0 ×ˢ Ioi 0)) :
    IntegrableOn (fun a : Fin 3 → ℝ => f (a i) * g (a (i.succAbove 0), a (i.succAbove 1)))
      (orth (Fin 3)) := by
  have hg' : IntegrableOn (fun y : Fin 2 → ℝ => g (y 0, y 1)) (orth (Fin 2)) := by
    rw [orth_two]
    exact ((volume_preserving_finTwoArrow ℝ).integrableOn_comp_preimage
      (MeasurableEquiv.measurableEmbedding _)).2 hg
  have h : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 * g (p.2 0, p.2 1))
      (Ioi 0 ×ˢ orth (Fin 2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hf hg'
  rw [orth_split i]
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _)).2 h

variable {μ M : ℝ}

private theorem pair {g h : ℝ → ℂ} (hg : CtOneInt μ M g) (hh : CtOneInt μ M h) :
    CtTwoInt μ M fun x y => g x * h y := by
  rw [CtTwoInt, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (Integrable.mul_prod hg hh).congr (.of_forall fun p => by ring)

private theorem right {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hg : CtOneInt μ M g) (hh : CtTwoInt μ M h) :
    IntegrableOn (fun a : Fin 3 → ℝ => ((ctReg μ M (a 0) * ctReg μ M (a 1) * ctReg μ M (a 2) : ℝ) :
      ℂ) * (g (a 0) * h (a 1) (a 2))) (orth (Fin 3)) :=
  (integrableOn_split 0 hg hh).congr (.of_forall fun a => by
    push_cast
    change _ * ((ctReg μ M (a 1) : ℂ) * ctReg μ M (a 2) * h (a 1) (a 2)) = _
    ring)

private theorem left {g : ℝ → ℂ} {h : ℝ → ℝ → ℂ} (hg : CtOneInt μ M g) (hh : CtTwoInt μ M h) :
    IntegrableOn (fun a : Fin 3 → ℝ => ((ctReg μ M (a 0) * ctReg μ M (a 1) * ctReg μ M (a 2) : ℝ) :
      ℂ) * (h (a 0) (a 1) * g (a 2))) (orth (Fin 3)) :=
  (integrableOn_split 2 hg hh).congr (.of_forall fun a => by
    push_cast
    change _ * ((ctReg μ M (a 0) : ℂ) * ctReg μ M (a 1) * h (a 0) (a 1)) = _
    ring)

/-- **The counterterm density is integrable against the regulator, if its factors are.** -/
theorem integrableOn_ctDens {m mγ Λ : ℝ} (h1 : ∀ g ∈ [ctF₁ 4, ctS₁ 4, ctF₁' 4, ctS₁' 4, ctV0One 4,
      ctV1One 4, ctV2One 4], CtOneInt (mγ / m) (Λ / m) g)
    (h2 : ∀ g ∈ [ctF₂ 4, ctS₂ 4, ctV0Two 4, ctV1Two 4], CtTwoInt (mγ / m) (Λ / m) g) :
    IntegrableOn (fun a => (setERegulator Finset.univ m (mγ, Λ) a : ℂ) * ctDens 4 a)
      (orth (Fin 3)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h1 h2
  obtain ⟨f, s, f', s', v0, v1, v2⟩ := h1
  obtain ⟨F, S, V0, V1⟩ := h2
  refine (((((((((right s V1).neg.sub (right f V0)).sub (left v0 F)).sub (left v1 S)).add
    (left v1 (pair s s'))).add (left v2 (pair s s))).add (left v1 (pair f s))).add
    (left v0 (pair f f))).add (left v0 (pair s f'))).congr (.of_forall fun a => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, setERegulator_univ, ctDens]
  ring

end QED.ThreeLoopE

end
