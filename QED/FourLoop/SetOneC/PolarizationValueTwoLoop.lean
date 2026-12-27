/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueLoops
public import QED.FourLoop.SetOneC.PolarizationValueTransport

/-!
# The two-loop polarization as a functional of its inner photon

At external energy below the electron mass the three two-loop graphs with a photon pair of masses
`a < b` are the integral of one weight `loopWeight` against
`1 / (z + a² / m²) - 1 / (z + b² / m²)`, where `z = photonArg` is the squared photon momentum on the
contour in units of `m²` (`pair_eq`). The weight is absolutely integrable against the square of a
propagator (`loop_weighs`). With the limit of the dressed graphs in terms of the same weight
(`DressedLimitStatement`) this gives the value of the dressed polarization. The limit is proved as
`dressedLimitStatement` in `QED.FourLoop.SetOneC.PolarizationValueFinal`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.ChainProof.SetALinkV QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.GradedProof.RPi4 (wCl wV wCl_VA_eq wCl_VB_eq wCl_VC_eq limT_eq)
open QED.GradedProof.VP2 (loopCount_repVA loopCount_repVB loopCount_repVC repVA repVB repVC
  repVA_isOnePI repVB_isOnePI repVC_isOnePI val0)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density)
open QED.ChainPilot.Same.Folded (mass)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-! ### The weight and the argument -/

/-- The squared momentum of the inner photon on the contour, in units of `m²`. -/
def photonArg (X : Params) (x : Loops 2) : ℂ :=
  dotC (bend 0 (x 1)) (bend 0 (x 1)) / ((X.m ^ 2 : ℝ) : ℂ)

/-- The size of `photonArg`. -/
def photonSize (X : Params) (x : Loops 2) : ℝ :=
  (sq3 (Fin.tail (x 1)) + 5 / 4 * (x 1 0) ^ 2) / X.m ^ 2

/-- The main electron loop, summed over the three graphs and contracted with the metric. -/
def loopSum (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) (x : Loops 2) : ℂ :=
  ∑ j, ∑ α, ∑ β, (Minkowski.metric α β : ℂ) * mainLoop j X k ![μ, ν] α β (x 0) (x 1)

/-- The normalization of the weight. -/
def loopUnit (X : Params) : ℂ :=
  zeta ^ 2 * (((2 * π) ^ (4 * 2) : ℝ) : ℂ)⁻¹ * (1 / I) * (((X.m ^ 2 : ℝ) : ℂ))⁻¹

/-- **The weight of the inner photon.** -/
def loopWeight (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) (x : Loops 2) : ℂ :=
  loopUnit X * loopSum X k μ ν x

/-- **The limit of the dressed graphs**, in terms of the weight of the two-loop graphs, at small
energy. This is proved as `dressedLimitStatement`. -/
def DressedLimitStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ k : Fin 4 → ℝ,
    0 ≤ Minkowski.dot k k → |k 0| < X.m → ∀ μ ν : Fin 4,
      Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) D
        Shares.DressedSel 3 k μ ν) (𝓝[>] 0)
        (𝓝 (Complex.I * ((X.e ^ 2 / (4 * π ^ 2) : ℝ) : ℂ) *
          ∫ v, (density X v : ℂ) *
            (∫ x, loopWeight X k μ ν x * pairPhoton X (photonArg X x) (mass v)) ∂QFT.Corner.μ))

/-! ### The argument stays away from the negative half line -/

theorem photonArg_eq (x : Loops 2) : photonArg X x =
    (((sq3 (Fin.tail (x 1)) - 3 / 4 * (x 1 0) ^ 2) / X.m ^ 2 : ℝ) : ℂ) -
      (((x 1 0) ^ 2 / X.m ^ 2 : ℝ) : ℂ) * I := by
  have h : dotC (bend 0 (x 1)) (bend 0 (x 1)) =
      ((sq3 (Fin.tail (x 1)) - 3 / 4 * (x 1 0) ^ 2 : ℝ) : ℂ) - (((x 1 0) ^ 2 : ℝ) : ℂ) * I := by
    rw [bend_eq, dotC_mk, add_zero]
    apply Complex.ext <;> simp [zeta, pow_two] <;> ring
  rw [photonArg, h]
  push_cast
  ring

theorem photonSize_nonneg (x : Loops 2) : 0 ≤ photonSize X x := by
  have := sq3_nonneg (Fin.tail (x 1))
  unfold photonSize
  positivity

theorem photonSize_low (hm : 0 < X.m) (x : Loops 2) (u : ℝ) (_hu : 0 ≤ u) :
    photonSize X x + u ≤ 3 * ‖photonArg X x + (u : ℂ)‖ := by
  rw [photonArg_eq]
  have hm2 := pow_pos hm 2
  set s := sq3 (Fin.tail (x 1)) / X.m ^ 2 with hs
  set t := (x 1 0) ^ 2 / X.m ^ 2 with ht
  have h0 : 0 ≤ s := div_nonneg (sq3_nonneg _) hm2.le
  have h1 : 0 ≤ t := div_nonneg (sq_nonneg _) hm2.le
  have e1 : photonSize X x = s + 5 / 4 * t := by rw [photonSize, hs, ht]; ring
  have e2 : (sq3 (Fin.tail (x 1)) - 3 / 4 * (x 1 0) ^ 2) / X.m ^ 2 = s - 3 / 4 * t := by
    rw [hs, ht]; ring
  rw [e1, e2]
  set w : ℂ := ((s - 3 / 4 * t : ℝ) : ℂ) - (t : ℂ) * I + (u : ℂ) with hw
  have r1 : w.re = s - 3 / 4 * t + u := by simp [hw]
  have r2 : w.im = -t := by simp [hw]
  have a1 := (le_abs_self _).trans (abs_re_le_norm w)
  have a2 := (neg_le_abs _).trans (abs_im_le_norm w)
  rw [r1] at a1
  rw [r2, neg_neg] at a2
  linarith

theorem photonSize_continuous (X : Params) : Continuous (photonSize X) := by
  have h : photonSize X = fun x : Loops 2 =>
      ((x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2 + 5 / 4 * (x 1 0) ^ 2) / X.m ^ 2 := by
    funext x
    simp only [photonSize, sq3, Fin.sum_univ_three]
    rfl
  rw [h]
  fun_prop

theorem photonArg_continuous (X : Params) : Continuous (photonArg X) := by
  have h : photonArg X = fun x : Loops 2 =>
      ((((x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2 - 3 / 4 * (x 1 0) ^ 2) / X.m ^ 2 : ℝ) : ℂ) -
        (((x 1 0) ^ 2 / X.m ^ 2 : ℝ) : ℂ) * I := by
    funext x
    rw [photonArg_eq]
    simp only [sq3, Fin.sum_univ_three]
    rfl
  rw [h]
  fun_prop

/-! ### The photon line -/

/-- The parameters with the photon pair `(a, b)`. -/
def withPair (X : Params) (a b : ℝ) : Params := { X with mγ := a, Λ := b }

theorem withPair_regulated (h : Regulated X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Regulated (withPair X a b) := ⟨h.he, h.hm, ha, hb, h.h₁, h.h₂, h.ha, h.hb⟩

/-- The photon with the pair of masses `(a, b)`, in units of the electron mass. -/
def pairFactor (X : Params) (a b : ℝ) (z : ℂ) : ℂ :=
  (z + ((a ^ 2 / X.m ^ 2 : ℝ) : ℂ))⁻¹ - (z + ((b ^ 2 / X.m ^ 2 : ℝ) : ℂ))⁻¹

theorem bridge_pair (hm : 0 < X.m) (a b : ℝ) (x : Loops 2) (α β : Fin 4) :
    Polarization.bridge (withPair X a b) 0 (bend 0 (x 1)) α β =
      (1 / I) * (((X.m ^ 2 : ℝ) : ℂ))⁻¹ * pairFactor X a b (photonArg X x) *
        (Minkowski.metric α β : ℂ) := by
  have h2 : ((X.m ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_pos hm 2).ne'
  have key (c : ℝ) : (denC c 0 (bend 0 (x 1)))⁻¹ =
      (((X.m ^ 2 : ℝ) : ℂ))⁻¹ * (photonArg X x + ((c ^ 2 / X.m ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [← mul_inv, photonArg, denC]
    congr 1
    rw [mul_add, mul_div_cancel₀ _ h2, ← ofReal_mul, mul_div_cancel₀ _ (pow_pos hm 2).ne']
    push_cast
    ring
  rw [Polarization.bridge, phC, pairFactor]
  change (1 / I) * (_ * ((denC a 0 (bend 0 (x 1)))⁻¹ - (denC b 0 (bend 0 (x 1)))⁻¹)) = _
  rw [key, key]
  ring

/-! ### The graphs -/

theorem low_shared {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
    (hκ : ∀ v, κ v = .gauge) (P : Params) (D : Ct) (g : Grading κ) :
    PowerCounting.Shared (flavors P) D g C := fun _ _ _ hf => (hf (hκ _)).elim

/-- The two ways to write a graph without external electron lines. -/
theorem value_zero {N : ℕ} {κ : Fin N → Wick.VertexKind} (P : Params) (C : Contraction 0 2 κ)
    (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    Graded.contractionValue P (flavors P) noCt C 0 0 0 ![k, -k] 0 0 ![μ, ν] =
      val0 P (flavors P) noCt k μ ν C := by
  have h1 : (0 : Fin 0 → Fin 4 → ℝ) = ![] := Subsingleton.elim _ _
  have h2 : (0 : Fin 0 → Fin 4) = ![] := Subsingleton.elim _ _
  rw [val0, h1, h2]

/-- One of the three graphs on the contour. -/
def graphAt (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) (j : Fin 3) (a b : ℝ) (x : Loops 2) : ℂ :=
  ∑ α, ∑ β, Polarization.bridge (withPair X a b) 0 (bend 0 (x 1)) α β *
    mainLoop j (withPair X a b) k ![μ, ν] α β (x 0) (x 1)

/-- The constant of a two-loop graph. -/
def twoUnit : ℂ := zeta ^ 2 * (((2 * π) ^ (4 * 2) : ℝ) : ℂ)⁻¹

theorem graph_VA (h : Regulated X) (hk : |k 0| < X.m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (graphAt X k μ ν 2 a b) ∧
      wV (flavors X) X.e GradedProof.VP2.aVA GradedProof.VP2.baseVA GradedProof.VP2.cVA a b k μ ν =
        twoUnit * ∫ x, graphAt X k μ ν 2 a b x := by
  have hY := withPair_regulated h ha hb
  have hl := graph_limit (D := noCt) hY (.of_one repVA_isOnePI (by decide))
    (low_shared (fun v => by revert v; decide) _ _ _) loopCount_repVA (by decide)
    validVA shift2_le entersVA hk
    ![μ, ν]
  have he : onContour (withPair X a b) noCt env_single single_2 shift2 k ![μ, ν] =
      graphAt X k μ ν 2 a b := funext fun x => contour_single_2 _ _ _ _ x
  rw [he] at hl
  refine ⟨hl.1, ?_⟩
  have e := congrFun (congrFun (congrFun
    (wCl_VA_eq (withPair X a b) (flavors X) noCt) k) μ) ν
  refine e.symm.trans (limT_eq ?_)
  rw [twoUnit, mul_assoc]
  exact hl.2.congr fun ε => value_zero { withPair X a b with ε } _ k μ ν

theorem graph_VB (h : Regulated X) (hk : |k 0| < X.m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (graphAt X k μ ν 1 a b) ∧
      wV (flavors X) X.e GradedProof.VP2.aVB GradedProof.VP2.baseVB GradedProof.VP2.cVB a b k μ ν =
        twoUnit * ∫ x, graphAt X k μ ν 1 a b x := by
  have hY := withPair_regulated h ha hb
  have hl := graph_limit (D := noCt) hY (.of_one repVB_isOnePI (by decide))
    (low_shared (fun v => by revert v; decide) _ _ _) loopCount_repVB (by decide)
    validVB shift1_le entersVB hk
    ![μ, ν]
  have he : onContour (withPair X a b) noCt env_single single_1 shift1 k ![μ, ν] =
      graphAt X k μ ν 1 a b := funext fun x => contour_single_1 _ _ _ _ x
  rw [he] at hl
  refine ⟨hl.1, ?_⟩
  have e := congrFun (congrFun (congrFun
    (wCl_VB_eq (withPair X a b) (flavors X) noCt) k) μ) ν
  refine e.symm.trans (limT_eq ?_)
  rw [twoUnit, mul_assoc]
  exact hl.2.congr fun ε => value_zero { withPair X a b with ε } _ k μ ν

theorem graph_VC (h : Regulated X) (hk : |k 0| < X.m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (graphAt X k μ ν 0 a b) ∧
      wV (flavors X) X.e GradedProof.VP2.aVC GradedProof.VP2.baseVC GradedProof.VP2.cVC a b k μ ν =
        twoUnit * ∫ x, graphAt X k μ ν 0 a b x := by
  have hY := withPair_regulated h ha hb
  have hl := graph_limit (D := noCt) hY (.of_one repVC_isOnePI (by decide))
    (low_shared (fun v => by revert v; decide) _ _ _) loopCount_repVC (by decide)
    validVC shift0_le entersVC hk
    ![μ, ν]
  have he : onContour (withPair X a b) noCt env_single single_0 shift0 k ![μ, ν] =
      graphAt X k μ ν 0 a b := funext fun x => contour_single_0 _ _ _ _ x
  rw [he] at hl
  refine ⟨hl.1, ?_⟩
  have e := congrFun (congrFun (congrFun
    (wCl_VC_eq (withPair X a b) (flavors X) noCt) k) μ) ν
  refine e.symm.trans (limT_eq ?_)
  rw [twoUnit, mul_assoc]
  exact hl.2.congr fun ε => value_zero { withPair X a b with ε } _ k μ ν

theorem graph_sum (hm : 0 < X.m) (a b : ℝ) (x : Loops 2) :
    twoUnit * (graphAt X k μ ν 2 a b x + graphAt X k μ ν 1 a b x + graphAt X k μ ν 0 a b x) =
      loopWeight X k μ ν x * pairFactor X a b (photonArg X x) := by
  have e (j : Fin 3) : graphAt X k μ ν j a b x =
      (1 / I) * (((X.m ^ 2 : ℝ) : ℂ))⁻¹ * pairFactor X a b (photonArg X x) *
        ∑ α, ∑ β, (Minkowski.metric α β : ℂ) * mainLoop j X k ![μ, ν] α β (x 0) (x 1) := by
    have hj (α β : Fin 4) : mainLoop j (withPair X a b) k ![μ, ν] α β (x 0) (x 1) =
        mainLoop j X k ![μ, ν] α β (x 0) (x 1) := by
      fin_cases j <;> rfl
    simp only [graphAt, bridge_pair hm, hj, Finset.mul_sum, mul_assoc]
  rw [e, e, e, loopWeight, loopSum, Fin.sum_univ_three, loopUnit, twoUnit]
  ring

/-- **The two-loop graphs as a functional of the inner photon.** -/
theorem pair_eq (h : Regulated X) (hk : |k 0| < X.m) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x => loopWeight X k μ ν x * pairFactor X a b (photonArg X x)) ∧
      twoLoopSum X a b k μ ν = ∫ x, loopWeight X k μ ν x * pairFactor X a b (photonArg X x) := by
  obtain ⟨iA, eA⟩ := graph_VA (μ := μ) (ν := ν) h hk ha hb
  obtain ⟨iB, eB⟩ := graph_VB (μ := μ) (ν := ν) h hk ha hb
  obtain ⟨iC, eC⟩ := graph_VC (μ := μ) (ν := ν) h hk ha hb
  have hi := ((iA.add iB).add iC).const_mul twoUnit
  have e1 := (integral_add (iA.add iB) iC).trans
    (congrArg (· + ∫ x, graphAt X k μ ν 0 a b x) (integral_add iA iB))
  simp only [← graph_sum h.hm]
  refine ⟨hi, ?_⟩
  refine Eq.trans ?_ (integral_const_mul _ _).symm
  refine Eq.trans ?_ (congrArg (twoUnit * ·) e1).symm
  rw [twoLoopSum, eA, eB, eC]
  ring

/-! ### The weight is integrable -/

theorem loopWeight_measurable (h : Regulated X) (hk : |k 0| < X.m) :
    AEStronglyMeasurable (loopWeight X k μ ν) := by
  have hm := h.hm
  have hc := photonArg_continuous X
  have hi := (pair_eq (μ := μ) (ν := ν) h hk hm (mul_pos two_pos hm)).1.aestronglyMeasurable
  have hp : Measurable fun x => (pairFactor X X.m (2 * X.m) (photonArg X x))⁻¹ := by
    unfold pairFactor
    exact (((hc.measurable.add_const _).inv).sub ((hc.measurable.add_const _).inv)).inv
  refine (hi.mul hp.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_)
  have h0 : pairFactor X X.m (2 * X.m) (photonArg X x) ≠ 0 := by
    have hn (u : ℝ) (hu : 0 < u) : photonArg X x + (u : ℂ) ≠ 0 := fun h0 => by
      have := photonSize_low hm x u hu.le
      rw [h0, norm_zero, mul_zero] at this
      linarith [photonSize_nonneg (X := X) x]
    have e1 : X.m ^ 2 / X.m ^ 2 = 1 := div_self (pow_pos hm 2).ne'
    have e2 : (2 * X.m) ^ 2 / X.m ^ 2 = 4 := by
      rw [mul_pow, mul_div_assoc, e1]; norm_num
    rw [pairFactor, e1, e2]
    intro h1
    have h2 := inv_injective (sub_eq_zero.mp h1)
    have h3 := add_left_cancel h2
    norm_num at h3
  simp only [Pi.mul_apply]
  exact mul_inv_cancel_right₀ h0 _

/-- **The weight decays enough for the square of a propagator.** -/
theorem loop_weighs (h : Regulated X) (hk : |k 0| < X.m) :
    Weighs volume (loopWeight X k μ ν) (photonArg X) (photonSize X) 3 := by
  have hm := h.hm
  have hM := loopWeight_measurable (μ := μ) (ν := ν) h hk
  refine ⟨photonSize_nonneg, photonSize_low hm, ?_, hM,
    (photonArg_continuous X).aestronglyMeasurable⟩
  have hi := (pair_eq (μ := μ) (ν := ν) h hk hm (mul_pos two_pos hm)).1.norm
  refine (hi.const_mul 6).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hM.norm.aemeasurable.div ((((photonSize_continuous X).measurable.const_add
      1).pow_const 2).aemeasurable)).aestronglyMeasurable
  have hN := photonSize_nonneg (X := X) x
  have hn (u : ℝ) (hu : 0 < u) : photonArg X x + (u : ℂ) ≠ 0 := fun h0 => by
    have := photonSize_low hm x u hu.le
    rw [h0, norm_zero, mul_zero] at this
    linarith
  have e1 : X.m ^ 2 / X.m ^ 2 = 1 := div_self (pow_pos hm 2).ne'
  have e2 : (2 * X.m) ^ 2 / X.m ^ 2 = 4 := by
    rw [mul_pow, mul_div_assoc, e1]; norm_num
  have e3 : pairFactor X X.m (2 * X.m) (photonArg X x) =
      3 * ((photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ)))⁻¹ := by
    have n1 := hn 1 one_pos
    have n4 := hn 4 four_pos
    rw [pairFactor, e1, e2]
    field_simp
    push_cast
    ring
  have up (u : ℝ) (hu : 0 ≤ u) (hu4 : u ≤ 4) :
      ‖photonArg X x + (u : ℂ)‖ ≤ 4 * (1 + photonSize X x) := by
    have b1 : ‖photonArg X x‖ ≤ 2 * photonSize X x := by
      rw [photonArg_eq]
      have hm2 := pow_pos hm 2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_div, abs_of_pos hm2, ← add_div, photonSize, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hm2.le
      have s0 := sq3_nonneg (Fin.tail (x 1))
      have t0 := sq_nonneg (x 1 0)
      rw [abs_of_nonneg t0]
      have : |sq3 (Fin.tail (x 1)) - 3 / 4 * (x 1 0) ^ 2| ≤
          sq3 (Fin.tail (x 1)) + 3 / 4 * (x 1 0) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg hu]
    linarith
  have hd : ‖(photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ))‖ ≤
      16 * (1 + photonSize X x) ^ 2 := by
    rw [norm_mul]
    calc _ ≤ (4 * (1 + photonSize X x)) * (4 * (1 + photonSize X x)) :=
          mul_le_mul (up 1 zero_le_one (by norm_num)) (up 4 (by norm_num) le_rfl) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hpos : 0 < ‖(photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ))‖ :=
    norm_pos_iff.mpr (mul_ne_zero (hn 1 one_pos) (hn 4 four_pos))
  have hS : 0 < (1 + photonSize X x) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity), norm_mul, e3, norm_mul, norm_inv, Complex.norm_ofNat,
    div_eq_mul_inv]
  have hinv : ((1 + photonSize X x) ^ 2)⁻¹ ≤
      16 * ‖(photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ))‖⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ hS]
    linarith
  calc _ ≤ ‖loopWeight X k μ ν x‖ *
        (16 * ‖(photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ))‖⁻¹) :=
      mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    _ ≤ _ := by
      have : 0 ≤ ‖loopWeight X k μ ν x‖ *
        ‖(photonArg X x + ((1 : ℝ) : ℂ)) * (photonArg X x + ((4 : ℝ) : ℂ))‖⁻¹ := by positivity
      linarith

/-! ### The value from the limit of the dressed graphs -/

/-- The interface statement at small energy follows from the limit of the dressed graphs: the
two-loop graphs are the same functional. -/
theorem low_of_limit (hd : DressedLimitStatement) : LowFunctionalStatement :=
  fun X D hX hD k h0 hk => ⟨Loops 2, inferInstance, volume, inferInstance, loopWeight X k,
    photonArg X, photonSize X, 3, (photonSize_continuous X).aestronglyMeasurable, fun μ ν =>
      ⟨loop_weighs hX.toRegulated hk, fun _ _ ha hab =>
        (pair_eq hX.toRegulated hk ha (ha.trans hab)).2, hd X D hX hD k h0 hk μ ν⟩⟩

/-- **The value of the dressed polarization follows from the limit of the nine dressed graphs.** -/
theorem polarizationValue_of_limit (hd : DressedLimitStatement) : PolarizationValueStatement :=
  polarizationValue_of_functional (functional_of_low (low_of_limit hd))

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
