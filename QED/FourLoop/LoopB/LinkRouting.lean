/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkArrange
public import QED.FourLoop.SetFour.LoopValueB

/-!
# Group IV(b): the change to the momenta of one arrangement

* `route E`: the four momenta of `gramAt` from the momenta of the outer photons, of the loop and of
  the inner photon in the arrangement `E`; `real_route`: these are the momenta of `photonMom`,
  `line` and `inner`;
* `integral_route`: the integral in these momenta, in units of the mass of the loop;
* `lineForm_units`: the electron line in these units.
-/

@[expose] public section

open MeasureTheory QED.TotalProof.Lbl Matrix

namespace QED.FourLoop.LoopB.Link

/-! ### The momenta -/

/-- **The four momenta** for the arrangement `E`. The outer momenta are `x.1`, the momentum of the
loop is `x.2.1` and that of the inner photon `x.2.2`. -/
def route (E : Fin 3) (x : (E4 × E4) × (E4 × E4)) : Fin 4 → E4 :=
  ![![-x.1.1, -x.1.2, -x.2.2, x.2.1], ![-x.1.1, -x.1.2, -x.2.2, x.2.1 - x.1.1],
    ![-x.1.2, -x.1.1, -x.2.2, x.2.1 - x.1.2]] E

theorem real_route (E : Fin 3) (x : (E4 × E4) × (E4 × E4)) :
    real (route E x) (photonMom E).1 = x.1.1 ∧ real (route E x) (photonMom E).2 = x.1.2 ∧
      real (route E x) (line E 0) = x.2.1 ∧ real (route E x) inner = x.2.2 := by
  fin_cases E <;> simp [route, real, photonMom, line, inner, Fin.sum_univ_four]

private theorem preserving_four :
    MeasurePreserving fun p : (E4 × E4) × (E4 × E4) => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
  have h := preserving_fourOf.comp
    ((measurePreserving_prod_add (volume : Measure E4) volume).prod
      (MeasurePreserving.id (volume : Measure (E4 × E4))))
  convert h using 1
  funext p
  simp [fourOf]

private theorem preserving_inner (v : E4) :
    MeasurePreserving fun x : E4 × E4 => (-x.2, x.1 - v) :=
  ((Measure.measurePreserving_neg (volume : Measure E4)).prod
    (measurePreserving_sub_right (volume : Measure E4) v)).comp Measure.measurePreserving_swap

private theorem preserving_skew {f : E4 × E4 → E4 × E4} (hf : MeasurePreserving f)
    {s : E4 × E4 → E4} (hs : Measurable s) :
    MeasurePreserving fun p : (E4 × E4) × (E4 × E4) => (f p.1, (-p.2.2, p.2.1 - s p.1)) := by
  have hm : Measurable (Function.uncurry fun (k x : E4 × E4) => (-x.2, x.1 - s k)) :=
    (measurable_snd.comp measurable_snd).neg.prodMk
      ((measurable_fst.comp measurable_snd).sub (hs.comp measurable_fst))
  exact hf.skew_product hm (.of_forall fun k => (preserving_inner (s k)).map_eq)

/-- The change of the momenta preserves the measure. -/
theorem preserving_route (E : Fin 3) : MeasurePreserving (route E) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure E4)).prod
    (Measure.measurePreserving_neg (volume : Measure E4))
  have key {f : E4 × E4 → E4 × E4} (hf : MeasurePreserving f) {s : E4 × E4 → E4}
      (hs : Measurable s) : MeasurePreserving fun p : (E4 × E4) × (E4 × E4) =>
        ![(f p.1).1, (f p.1).2, -p.2.2, p.2.1 - s p.1] :=
    preserving_four.comp (preserving_skew hf hs)
  fin_cases E
  · convert key hn (s := fun _ => 0) measurable_const using 1
    funext p
    simp [route]
  · exact key hn measurable_fst
  · exact key (hn.comp Measure.measurePreserving_swap) measurable_snd

/-- **The integral in the momenta of the arrangement** `E`, in units of the mass `M` of the
loop. -/
theorem integral_route (E : Fin 3) {M : ℝ} (hM : 0 < M) {F : (Fin 4 → E4) → ℂ}
    (hF : Integrable F) :
    Integrable (fun k : E4 × E4 => ∫ x : E4 × E4, F (M • route E (k, x))) ∧
      ∫ ℓ, F ℓ = (M : ℂ) ^ 16 * ∫ k : E4 × E4, ∫ x : E4 × E4, F (M • route E (k, x)) :=
  integral_units (preserving_route E) hM hF

/-! ### The electron line -/

private theorem linePropagator_units {M : ℝ} (hM : 0 < M) (k : E4) :
    linePropagator M⁻¹ k = (M : ℂ) • linePropagator 1 (M • k) := by
  have hc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : electronDen 1 (M • k) = (M : ℂ) ^ 2 * electronDen M⁻¹ k := by
    simp only [electronDen, sqE, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    push_cast
    field_simp
  have h2 : numE M⁻¹ (restE M⁻¹ - castE k) =
      (M : ℂ)⁻¹ • numE 1 (restE 1 - castE (M • k)) := by
    have h3 : restE M⁻¹ - castE k = (M : ℂ)⁻¹ • (restE 1 - castE (M • k)) := by
      have h4 : castE (M • k) = (M : ℂ) • castE k := by
        funext μ
        simp [castE]
      have h5 : restE M⁻¹ = (M : ℂ)⁻¹ • restE 1 := by
        funext μ
        fin_cases μ <;> simp [restE, mul_comm]
      rw [h4, h5, smul_sub, inv_smul_smul₀ hc]
    rw [h3]
    simp only [numE, slashE, Pi.smul_apply, smul_sub, smul_smul, smul_eq_mul, Finset.smul_sum]
    push_cast
    rw [mul_one]
  rw [linePropagator, linePropagator, h1, h2, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **The electron line in units of the mass** `M`. -/
theorem lineForm_units {M : ℝ} (hM : 0 < M) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    lineForm M⁻¹ k₁ k₃ a u ρ = (M : ℂ) ^ 2 * lineForm 1 (M • k₁) (M • k₃) a u ρ := by
  simp only [lineForm, lineTrace, linePropagator_units hM, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  ring

end QED.FourLoop.LoopB.Link

end
