/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRayBase
import QED.TwoLoop.UnitSCReduceCChengWu
import QED.TwoLoop.UnitXGraphReduceChengWu
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The closed radial integrals of the four graphs

The polynomials of each graph are homogeneous in the parameters, so on a ray the integrand is a
linear function of the radius times the exponentials.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.TwoLoop.UnitLGraphReduce QED.TwoLoop.UnitSCReduce QED.TwoLoop.UnitXGraph
open QED.ChainProof.SetCRegDisp QED.ChainProof.SetCUnitM
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Ray
variable {r a x b y : ℝ}

theorem gU_smul (r A B a b : ℝ) :
    gU (r * A) (r * B) (r * a) (r * b) = r ^ 2 * gU A B a b := by
  unfold gU ga gS gc
  ring

theorem gE_smul (hr : 0 < r) (A B a b : ℝ) :
    gE (r * A) (r * B) (r * a) (r * b) = r * gE A B a b := by
  have h : ga (r * A) (r * B) (r * b) * (r * A + r * B) + (r * B) ^ 2 * (r * a) =
      r ^ 3 * (ga A B b * (A + B) + B ^ 2 * a) := by
    unfold ga gS gc
    ring
  rw [gE, gE, h, gU_smul, show r ^ 3 = r ^ 2 * r by ring, mul_assoc,
    mul_div_mul_left _ _ (by positivity), mul_div_assoc]

theorem gCE_smul (hr : 0 < r) (o y₃ y₄ a b : ℝ) :
    gCE (r * o) (r * y₃) (r * y₄) (r * a) (r * b) = r * gCE o y₃ y₄ a b := by
  rw [gCE, gCE, gCEn_smul, gCU_smul, show r ^ 3 = r ^ 2 * r by ring, mul_assoc,
    mul_div_mul_left _ _ (by positivity), mul_div_assoc]

theorem gXE_smul (hr : 0 < r) (A M c a b : ℝ) :
    gXE (r * A) (r * M) (r * c) (r * a) (r * b) = r * gXE A M c a b := by
  rw [gXE, gXE, gXEn_smul, gXU_smul, show r ^ 3 = r ^ 2 * r by ring, mul_assoc,
    mul_div_mul_left _ _ (by positivity), mul_div_assoc]

/-- The ladder polynomial on a ray. -/
theorem coreL_ray (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    r ^ 3 * coreL (r • w) = w 0 * w 1 * (r * Frame.L₁ w + Frame.L₂ w) := by
  have hU := (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)).ne'
  have hQ : gQ (r * w 0) (r * w 1) (r * w 2) (r * w 3) =
      r ^ 5 * gQ (w 0) (w 1) (w 2) (w 3) := by
    unfold gQ ga gS gc
    ring
  have hc : 9 * gc (r * w 1) (r * w 3) + ga (r * w 0) (r * w 1) (r * w 3) =
      r ^ 2 * (9 * gc (w 1) (w 3) + ga (w 0) (w 1) (w 3)) := by
    unfold ga gS gc
    ring
  simp only [coreL, Frame.L₁, Frame.L₂, Frame.UL, Pi.smul_apply, smul_eq_mul]
  rw [hQ, hc, gU_smul]
  field_simp

/-- The self-energy polynomial on a ray. -/
theorem coreS_ray (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    r ^ 3 * coreS (r • w) = w 0 ^ 2 / 2 * (r * selfCoef1 w + selfCoef2 w) := by
  have hU := (gU_pos (hw 0) (hw 1) (hw 2) (hw 3)).ne'
  have h₁ : selfN1 (r * w 0) (r * w 1) (r * w 2) (r * w 3) =
      r ^ 8 * selfN1 (w 0) (w 1) (w 2) (w 3) := by
    unfold selfN1 gU ga gS gc
    ring
  have h₂ : selfN2 (r * w 0) (r * w 1) (r * w 2) (r * w 3) =
      r ^ 5 * selfN2 (w 0) (w 1) (w 2) (w 3) := by
    unfold selfN2 gU ga gS gc
    ring
  simp only [coreS, selfCoef1, selfCoef2, Pi.smul_apply, smul_eq_mul]
  rw [h₁, h₂, gU_smul]
  field_simp

/-- The coefficient of the radius in the corner graph. -/
def cornerOne (q : Fin 5 → ℝ) : ℝ :=
  gCW (q 0) (q 1) (q 2) (q 4) * gCM1 (q 0) (q 0 / 2) (q 1) (q 2) (q 3) (q 4) /
    (2 * gCU (q 0) (q 1) (q 2) (q 3) (q 4) ^ 6)
/-- The constant coefficient of the corner graph. -/
def cornerTwo (q : Fin 5 → ℝ) : ℝ :=
  -(gCM2 (q 0) (q 0 / 2) (q 1) (q 2) (q 3) (q 4) /
    (2 * gCU (q 0) (q 1) (q 2) (q 3) (q 4) ^ 5))

/-- The corner polynomial on a ray. -/
theorem coreC_ray (hr : 0 < r) {q : Fin 5 → ℝ} (hq : ∀ i, 0 < q i) :
    r ^ 4 * coreC (r • q) = q 0 * (r * cornerOne q + cornerTwo q) := by
  have hU := (gCU_pos (hq 0) (hq 1) (hq 2) (hq 3) (hq 4)).ne'
  simp only [coreC, cornerOne, cornerTwo, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc r (q 0) 2, gCW_smul, gCM1_smul, gCM2_smul, gCU_smul]
  field_simp
  ring

/-- The coefficient of the radius in the crossed graph. -/
def crossOne (z : Fin 5 → ℝ) : ℝ :=
  z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
    (2 * gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 6)
/-- The constant coefficient of the crossed graph. -/
def crossTwo (z : Fin 5 → ℝ) : ℝ :=
  -(z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
    (2 * gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 5))

/-- The crossed polynomial on a ray. -/
theorem coreX_ray (hr : 0 < r) {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i) :
    r ^ 4 * coreX (r • z) = r * crossOne z + crossTwo z := by
  have hU := (gXU_pos (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)).ne'
  simp only [coreX, crossOne, crossTwo, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc r (z 1) 2, gPsi1_smul, gPsi2_smul, gXU_smul]
  field_simp
  ring

/-- The two photon factors on a ray, for either position of the dressed photon. -/
theorem photons (o : Bool) (u v : ℝ) :
    (if o then drop a x u * drop b y v else drop b y u * drop a x v) =
      drop a x (if o then u else v) * drop b y (if o then v else u) := by
  cases o
  · exact mul_comm _ _
  · rfl

/-- The photon factors of a graph with four parameters. -/
theorem photons_wide (o : Bool) (w : Fin 4 → ℝ) :
    (if o then pairDrop a x b y (wide (r • w)) else pairDrop b y a x (wide (r • w))) =
      drop a x (r * if o then w 2 else w 3) * drop b y (r * if o then w 3 else w 2) := by
  refine (photons o (r * w 2) (r * w 3)).trans ?_
  cases o <;> rfl

/-- The photon factors of a graph with five parameters. -/
theorem photons_five (o : Bool) (q : Fin 5 → ℝ) :
    (if o then pairDrop a x b y (r • q) else pairDrop b y a x (r • q)) =
      drop a x (r * if o then q 3 else q 4) * drop b y (r * if o then q 4 else q 3) := by
  refine (photons o (r * q 3) (r * q 4)).trans ?_
  cases o <;> rfl

theorem choice {u v : ℝ} (o : Bool) (hu : 0 < u) (hv : 0 < v) : 0 < if o then u else v := by
  cases o
  · exact hv
  · exact hu

/-- Regrouping of the factors on a ray. -/
theorem regroup {m k p c l e d : ℝ} (h : m * k = c * l) (hp : p = d) :
    m * (k * e * p) = c * (l * e * d) := by
  rw [hp]
  linear_combination e * d * h
end Ray

/-- **The radial integral of the ladder integrand.** -/
theorem rayL : RayL := by
  intro o a x b y w ha hx hb hy hw
  rw [Frame.ladder_span]
  refine Ray.closed (gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)) (Ray.choice o (hw 2) (hw 3))
    (Ray.choice o (hw 3) (hw 2)) ha hx hb hy _ _ _ fun r hr => ?_
  have hE : Frame.eL (r • w) = r * Frame.eL w := Ray.gE_smul hr _ _ _ _
  rw [hE]
  exact Ray.regroup (Ray.coreL_ray hr hw) (Ray.photons_wide o _)

/-- **The radial integral of the self-energy integrand.** -/
theorem rayS : RayS := by
  intro o a x b y w ha hx hb hy hw
  rw [Frame.self_span]
  refine Ray.closed (gE_nonneg (hw 0) (hw 1) (hw 2) (hw 3)) (Ray.choice o (hw 2) (hw 3))
    (Ray.choice o (hw 3) (hw 2)) ha hx hb hy _ _ _ fun r hr => ?_
  have hE : selfE (r • w) = r * Frame.eL w := Ray.gE_smul hr _ _ _ _
  rw [hE]
  exact Ray.regroup (Ray.coreS_ray hr hw) (Ray.photons_wide o _)

/-- **The radial integral of the corner integrand.** -/
theorem rayC : RayC := by
  intro o a x b y q ha hx hb hy hq
  have h : Frame.corner o b y (gap a x) q = q 0 * Frame.span (Ray.cornerOne q) (Ray.cornerTwo q)
      (gCE (q 0) (q 1) (q 2) (q 3) (q 4)) (if o then q 3 else q 4) (if o then q 4 else q 3)
      b y (gap a x) := by
    simp only [Frame.corner, Frame.termC, cornerTermDressed, Frame.span, Frame.node,
      Ray.cornerOne, Ray.cornerTwo]
    ring
  rw [h]
  refine Ray.closed (gCE_nonneg (hq 0) (hq 1) (hq 2) (hq 3) (hq 4))
    (Ray.choice o (hq 3) (hq 4)) (Ray.choice o (hq 4) (hq 3)) ha hx hb hy _ _ _ fun r hr => ?_
  rw [Ray.gCE_smul hr]
  exact Ray.regroup (Ray.coreC_ray hr hq) (Ray.photons_five o _)

/-- **The radial integral of the crossed integrand.** -/
theorem rayX : RayX := by
  intro a x b y z ha hx hb hy hz
  have h : Cubic.crossAt (gap a x) b z - Cubic.crossAt (gap a x) y z =
      1 * Frame.span (Ray.crossOne z) (Ray.crossTwo z)
        (gXE (z 0) (z 1) (z 2) (z 3) (z 4)) (z 4) (z 3) b y (gap a x) := by
    simp only [Cubic.crossAt, Frame.span, Frame.node, Ray.crossOne, Ray.crossTwo]
    ring
  rw [h]
  refine Ray.closed (gXE_nonneg (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)) (hz 4) (hz 3)
    ha hx hb hy _ _ _ fun r hr => ?_
  have hp : pairDrop b y a x (r • z) = drop a x (r * z 4) * drop b y (r * z 3) := mul_comm _ _
  rw [Ray.gXE_smul hr]
  exact Ray.regroup ((Ray.coreX_ray hr hz).trans (one_mul _).symm) hp
end
end QED.ChainPilot.Twin.Space
end
