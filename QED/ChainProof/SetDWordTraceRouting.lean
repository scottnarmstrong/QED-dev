/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
public import QED.ThreeLoopD.SetDTraceCovNumerator
public import QED.TwoLoop.PauliZero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Routing the set (d) model words into the trace family

The two photon momenta are unchanged. The third loop coordinate selects the
base of the canonical triangle in `QED/ThreeLoopD/SetDTraceCovNumerator.lean`.
-/

public section

namespace QED.ChainProof.SetDWordTrace

open QED.Algebra.DiracTrace QED.ChainProof.SetDNest QED.ChainProof.SetDWard
open QED.Integration.LoopParam QED.ThreeLoopD.SetDTrace QED.TwoLoop.PauliZero

/-- The integral change of the three loop coordinates, applied to each spacetime component. -/
@[expose] def sdWordTraceRouteMatrix (o : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if o then !![1, 0, 0; 0, 1, 0; -1, -1, 1] else !![1, 0, 0; 0, 1, 0; 0, 0, -1]

theorem sdWordTrace_route_det (o : Bool) :
    (sdWordTraceRouteMatrix o).det = if o then 1 else -1 := by
  cases o <;> norm_num [sdWordTraceRouteMatrix, Matrix.det_fin_three]

/-- The family coordinates before complexification. -/
@[expose] def sdWordTraceRouteReal (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![ℓ 0, ℓ 1, if o then ℓ 2 - ℓ 0 - ℓ 1 else -ℓ 2]

theorem sdWordTrace_route_apply (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) (s : Fin 3) (μ : Fin 4) :
    sdWordTraceRouteReal o ℓ s μ = ∑ t, (sdWordTraceRouteMatrix o s t : ℝ) * ℓ t μ := by
  cases o <;> fin_cases s <;>
    simp [sdWordTraceRouteReal, sdWordTraceRouteMatrix, Fin.sum_univ_three]
  ring

/-- Pull a common family routing back to the model coordinates. -/
@[expose] def sdWordTraceUnroute (o : Bool) (k : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![k 0, k 1, if o then k 2 + k 0 + k 1 else -k 2]

theorem sdWordTrace_route_unroute (o : Bool) (k : Fin 3 → Fin 4 → ℝ) :
    sdWordTraceRouteReal o (sdWordTraceUnroute o k) = k := by
  funext s μ
  cases o <;> fin_cases s <;> simp [sdWordTraceRouteReal, sdWordTraceUnroute]
  ring

theorem sdWordTrace_unroute_route (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdWordTraceUnroute o (sdWordTraceRouteReal o ℓ) = ℓ := by
  funext s μ
  cases o <;> fin_cases s <;> simp [sdWordTraceRouteReal, sdWordTraceUnroute]
  ring

/-- The routed loop coordinates as arguments to the complex trace. -/
@[expose] def sdWordTraceRoute (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℂ :=
  fun i μ => (sdWordTraceRouteReal o ℓ i μ : ℂ)

/-- Rotate the gap trace to put its external vertex first. -/
@[expose] def sdWordTraceSlot (g : Fin 3) (j : Fin 4) : Fin 4 :=
  j + (![1, 2, 3] : Fin 3 → Fin 4) g

/-- The P8 tag of a model orientation and gap. -/
@[expose] def sdWordTraceSigma (o : Bool) (g : Fin 3) : Fin 6 :=
  (if o then ![2, 1, 5] else ![0, 3, 4]) g

theorem sdWordTrace_sigma_bijective :
    Function.Bijective (fun og : Bool × Fin 3 => sdWordTraceSigma og.1 og.2) := by
  constructor
  · intro ⟨o, g⟩ ⟨o', g'⟩ h
    cases o <;> cases o' <;> fin_cases g <;> fin_cases g' <;>
      simp_all [sdWordTraceSigma]
  · intro i
    fin_cases i
    · exact ⟨(false, 0), rfl⟩
    · exact ⟨(true, 1), rfl⟩
    · exact ⟨(true, 0), rfl⟩
    · exact ⟨(false, 1), rfl⟩
    · exact ⟨(false, 2), rfl⟩
    · exact ⟨(true, 2), rfl⟩

theorem sdWordTrace_slot_active (o : Bool) (g : Fin 3) (j : Fin 4) :
    sdWordTraceSlot g j ∈ sdTraceActiveSlots (sdWordTraceSigma o g) ↔ (sdSlots g j).2 := by
  cases o <;> fin_cases g <;> fin_cases j <;> decide +kernel

/-- Each of the nine model lines is sent to its canonical family index. -/
@[expose] def sdWordTraceLine (o : Bool) (g : Fin 3) : Fin 9 → Fin 9 :=
  Fin.addCases (motive := fun _ => _) (fun i : Fin 5 => i.castAdd 4) (fun j =>
    sdTraceLoopDenIndex (sdTraceLoopOrder (sdWordTraceSigma o g) (sdWordTraceSlot g j)))

/-- The line map on a word with the extra propagator from a denominator derivative. -/
@[expose] def sdWordTraceBumpLine (o : Bool) (g : Fin 3) (j : Fin 4) : Fin 10 → Fin 9 :=
  sdParamRepeat (sdWordTraceLine o g) j

/-- The powers of the canonical family lines in an individual word. -/
@[expose] def sdWordTraceExponent (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (i : Fin 9) : ℕ :=
  (Finset.univ.filter (fun t => sdWordTraceLine o g t = i)).card +
    if bump && (sdWordTraceLine o g (j.natAdd 5) == i) then 1 else 0

theorem sdWordTrace_exponents_le : ∀ (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool)
    (i : Fin 9),
    sdWordTraceExponent o g j bump i ≤ (![1, 1, 1, 1, 1, 3, 3, 3, 0] : Fin 9 → ℕ) i := by
  decide +kernel

/-- The family exponent vector groups all factors, including the repeated bump line. -/
theorem sdWordTrace_prod_eq_exponents {R : Type*} [CommMonoid R] (D : Fin 9 → R)
    (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (∏ t, D (sdWordTraceLine o g t)) *
        (if bump then D (sdWordTraceLine o g (j.natAdd 5)) else 1) =
      ∏ i, D i ^ (sdWordTraceExponent o g j bump i) := by
  have he : (∏ i : Fin 9, D i ^ (if bump && (sdWordTraceLine o g (j.natAdd 5) == i)
      then 1 else 0)) = (if bump then D (sdWordTraceLine o g (j.natAdd 5)) else 1) := by
    cases bump <;> simp [pow_ite]
  rw [← Finset.prod_fiberwise' Finset.univ (sdWordTraceLine o g) D]
  simp only [Finset.prod_const, sdWordTraceExponent, pow_add, Finset.prod_mul_distrib, he]

private theorem dotV_cast (v : Fin 4 → ℝ) :
    dotV (fun μ => (v μ : ℂ)) (fun μ => (v μ : ℂ)) = (Minkowski.dot v v : ℂ) := by
  simp only [dotV, Minkowski.dot, Complex.ofReal_sum, Complex.ofReal_mul]

private def familyMomentum {R : Type*} [Add R] [Sub R] (p x y L : R) : Fin 9 → R :=
  ![x, y, x + y, p - x, p - x - y, L, L + x, L + x + y, L + p]

private def familyMass (i : Fin 9) : ℕ := if 3 ≤ i.val ∧ i.val < 8 then 1 else 0

private theorem sdTraceDen_eq_family (x y L : Fin 4 → ℂ) (i : Fin 9) :
    sdTraceDen x y L i =
      let v := familyMomentum sdUnitRestMomentum x y L i
      dotV v v + familyMass i := by
  fin_cases i <;> simp [sdTraceDen, familyMomentum, familyMass]

private theorem model_mass (o : Bool) (g : Fin 3) (i : Fin 9) :
    sdParamMasses 0 1 1 i ^ 2 = (familyMass (sdWordTraceLine o g i) : ℝ) := by
  cases o <;> fin_cases g <;> fin_cases i <;> norm_num [sdParamMasses,
    sdWordTraceLine, sdWordTraceSigma, sdWordTraceSlot, sdTraceLoopOrder, sdTraceLoopDenIndex,
    familyMass, Fin.addCases, Fin.castLT, Fin.subNat, Fin.addNat, Fin.natAdd, Fin.add_def]

private theorem model_momentum (o : Bool) (g : Fin 3) (i : Fin 9) (ℓ : Fin 3 → Fin 4 → ℝ) :
    lineMomentum (sdParamAlpha o g) (sdParamOffsets g (restMomentum 1) 0) i ℓ =
      let k := sdWordTraceRouteReal o ℓ
      let v := familyMomentum (restMomentum 1) (k 0) (k 1) (k 2) (sdWordTraceLine o g i)
      if o = false ∧ 5 ≤ i.val then -v else v := by
  funext μ
  cases o <;> fin_cases g <;> fin_cases i <;>
    norm_num [lineMomentum, sdParamAlpha, sdParamRows, sdParamClass, sdWardRows, sdParamOffsets,
      sdSlots, Fin.sum_univ_three, Fin.addCases, sdWordTraceRouteReal, sdWordTraceLine,
      sdWordTraceSigma, sdWordTraceSlot, sdTraceLoopOrder, sdTraceLoopDenIndex, familyMomentum,
      Fin.castLT, Fin.subNat, Fin.addNat, Fin.natAdd, Fin.add_def] <;>
    ring

private theorem familyMomentum_cast (o : Bool) (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 9) :
    let k := sdWordTraceRouteReal o ℓ
    let K := sdWordTraceRoute o ℓ
    (fun μ => ((familyMomentum (restMomentum 1) (k 0) (k 1) (k 2) i μ : ℝ) : ℂ)) =
      familyMomentum sdUnitRestMomentum (K 0) (K 1) (K 2) i := by
  have hp : (fun μ => (restMomentum 1 μ : ℂ)) = sdUnitRestMomentum := by
    funext μ
    fin_cases μ <;> simp [restMomentum, sdUnitRestMomentum]
  have h (μ : Fin 4) := congrFun hp μ
  funext μ
  fin_cases i <;> simp [familyMomentum, sdWordTraceRoute, ← h μ]

/-- The word and trace denominators agree under the explicit integral change of coordinates. -/
theorem sdWordTrace_lineDenom (o : Bool) (g : Fin 3) (i : Fin 9) (ℓ : Fin 3 → Fin 4 → ℝ) :
    lineDenom (sdParamAlpha o g) (sdParamOffsets g (restMomentum 1) 0)
      (sdParamMasses 0 1 1) 0 i ℓ =
      sdTraceDen (sdWordTraceRoute o ℓ 0) (sdWordTraceRoute o ℓ 1) (sdWordTraceRoute o ℓ 2)
        (sdWordTraceLine o g i) := by
  rw [sdTraceDen_eq_family, lineDenom, model_momentum, model_mass o g i]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [← familyMomentum_cast, dotV_cast]
  congr 1
  split
  · simp [Minkowski.dot, Pi.neg_apply, neg_mul, mul_neg]
  · rfl

/-- In a denominator derivative the appended propagator uses the same canonical denominator. -/
theorem sdWordTrace_bumped_lineDenom (o : Bool) (g : Fin 3) (j : Fin 4) (i : Fin 10)
    (ℓ : Fin 3 → Fin 4 → ℝ) :
    lineDenom (sdParamRepeat (sdParamAlpha o g) j)
      (sdParamRepeat (sdParamOffsets g (restMomentum 1) 0) j)
      (sdParamRepeat (sdParamMasses 0 1 1) j) 0 i ℓ =
      sdTraceDen (sdWordTraceRoute o ℓ 0) (sdWordTraceRoute o ℓ 1) (sdWordTraceRoute o ℓ 2)
        (sdWordTraceBumpLine o g j i) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · have h := sdWordTrace_lineDenom o g (j.natAdd 5) ℓ
    unfold lineDenom lineMomentum at h ⊢
    simpa only [sdWordTraceBumpLine, sdParamRepeat, Fin.snoc_last] using h
  · have h := sdWordTrace_lineDenom o g t ℓ
    unfold lineDenom lineMomentum at h ⊢
    simpa only [sdWordTraceBumpLine, sdParamRepeat, Fin.snoc_castSucc] using h

end QED.ChainProof.SetDWordTrace
