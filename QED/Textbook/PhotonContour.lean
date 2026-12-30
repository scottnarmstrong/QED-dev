/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.PhotonDifference
public import QED.FourLoop.SetOneD.RowsPaths
public import QED.FourLoop.SetOneC.PolarizationValueWard

@[expose] public section

open Filter Topology MeasureTheory Complex Matrix
open QED.WickModel QED.Graded QED.OrderNine
open QED.PowerCounting QED.PowerCounting.Polarization
open QED.PowerCounting.Frame
open QED.Dirac QED.OneLoop QED.ChainProof.RepsIntBB
open QED.TwoLoop.Bridge QED.GradedProof
open QED.FourLoop.DressedLoop.PolarizationValue
open QED.FourLoop.QuenchedLoop.Rows
open scoped Classical

namespace QED.Textbook

noncomputable section

variable {t G d s : ℕ} {P : Params} {D : Ct}

/-- Moving the real spatial component of the loop momentum is a shift on the contour. -/
theorem bend_slide (v : Vec) (z : ℝ) :
    bend 0 (slide v z) = bend 0 v + cv (z • dir) := by
  rw [slide, bend_add]
  congr 1
  funext i
  fin_cases i <;> simp [bend, Plane.point, Plane.diag, Matrix.mulVec_diagonal, cv, dir_zero]

/-- The slash of a spatial shift of the loop momentum. -/
theorem slash_bend_slide (v : Vec) (z : ℝ) :
    slashC (bend 0 (slide v z)) = slashC (bend 0 v) + z • gamma 2 := by
  rw [bend_slide, slash_add_complex, slashC_cv, slash_smul, slash_dir]
  congr 1

/-- One vertex and its outgoing fermion propagator on the fixed contour. -/
def contourLink (P : Params) (D : Ct) (r : Loops t) (v : Vec) (u : Paint s)
    (y : Gauge G) (a : Step t G) : Mat :=
  let p := bend 0 (v + realize r a.offset)
  Polarization.insertion P D (u (.inl ())) y p a.port * prop P 0 (u (.inl ())) p

private theorem contour_mass {f : Fields} (hP : Regulated P) :
    0 < (flavors P).mass f :=
  hP.hm.trans_le (QED.FourLoop.DressedLoop.Flavour.mass_ge hP f)

/-- A fermion propagator difference at finite spatial momentum equals the two propagators
with the contracted photon vertex between them, on the fixed contour. -/
theorem contour_prop_difference (hP : Regulated P) (f : Fields) (v : Vec) (z : ℝ) :
    prop P 0 f (bend 0 (slide v (-z))) - prop P 0 f (bend 0 v) =
      ((z : ℂ) / P.e) •
        (prop P 0 f (bend 0 (slide v (-z))) * gaugeV P 2 * prop P 0 f (bend 0 v)) := by
  have he : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.he
  have h1 : bend 0 v = bend 0 (slide v (-z)) + cv (z • dir) := by
    rw [← bend_slide, ← slide_add]
    rw [neg_add_cancel, slide_zero]
  have h2 : QED.FourLoop.DressedLoop.PolarizationValue.contracted P (cv (z • dir)) =
      (z : ℂ) • gaugeV P 2 := by
    rw [QED.FourLoop.DressedLoop.PolarizationValue.contracted, slashC_cv, slash_smul,
      slash_dir, gaugeV]
    rw [smul_comm]
  have h := (line_ward (f := f) h1
    (bend_den (by simpa using contour_mass (f := f) hP) _)
    (bend_den (by simpa using contour_mass (f := f) hP) _)).1
  rw [h2, Matrix.mul_smul, Matrix.smul_mul] at h
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, h, smul_smul, inv_mul_cancel₀ he, one_smul]

/-- Moving the spatial loop momentum through a kinetic counterterm produces its local current. -/
theorem contour_kinetic_difference (hP : Regulated P) (f : Fields) (v : Vec) (z : ℝ) :
    kinetic P D f (bend 0 (slide v (-z))) - kinetic P D f (bend 0 v) =
      ((z : ℂ) / P.e) • (((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • gaugeV P 2) := by
  have he : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.he
  rw [kinetic, kinetic, slash_bend_slide, gaugeV,
    show (-z) • gamma 2 = ((-z : ℝ) : ℂ) • gamma 2 from rfl]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, ofReal_neg]
  field_simp [he]
  ring

/-- The difference of a vertex-propagator factor is its cut contribution plus the contact current
when the vertex is a kinetic counterterm. -/
theorem contourLink_difference (hP : Regulated P) (r : Loops t) (v : Vec) (z : ℝ)
    (u : Paint s) (y : Lor G) (a : Step t G) :
    contourLink P D r (slide v (-z)) u y.1 a - contourLink P D r v u y.1 a =
      ((z : ℂ) / P.e) •
        (contourLink P D r (slide v (-z)) u y.1 a * contourLink P D r v u y.1 a.probe +
          if a.port.isSome then 0 else
            ((P.e^2 * D.d₂ (u (.inl ())) 0 : ℝ) : ℂ) •
              contourLink P D r v u y.1 a.probe) := by
  let f := u (.inl ())
  let p := v + realize r a.offset
  let A := Polarization.insertion P D f y.1 (bend 0 (slide p (-z))) a.port
  let B := Polarization.insertion P D f y.1 (bend 0 p) a.port
  let S := prop P 0 f (bend 0 (slide p (-z)))
  let T := prop P 0 f (bend 0 p)
  let J := gaugeV P 2
  have hS : S - T = ((z : ℂ) / P.e) • (S * J * T) := contour_prop_difference hP f p z
  have hAB : A - B = ((z : ℂ) / P.e) •
      (if a.port.isSome then 0 else ((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • J) := by
    cases ha : a.port
    · simp only [A, B, ha, Polarization.insertion, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      exact contour_kinetic_difference hP f p z
    · simp [A, B, ha, Polarization.insertion]
  simp only [contourLink, Step.probe, Polarization.insertion, y.2 1, slide_shift]
  change A * S - B * T = ((z : ℂ) / P.e) •
    (A * S * (J * T) + (if a.port.isSome then 0 else
      ((P.e^2 * D.d₂ f 0 : ℝ) : ℂ) • (J * T)))
  calc
    _ = A * (S - T) + (A - B) * T := by noncomm_ring
    _ = _ := by
      rw [hS, hAB]
      cases a.port <;>
        simp [smul_add, mul_assoc]

end

end QED.Textbook

end
