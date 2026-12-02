/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardTriangleShift
public import QED.ChainProof.SetDWardTriangleEnergy

/-! # The spatial derivative of the model's triangle after energy integration -/

public section

open MeasureTheory Complex
open scoped Matrix.Norms.Operator

namespace QED.ChainProof.SetDNest

open QED.WickModel
open QED.OneLoop (photonPropagator electronPropagator)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero photonPropagator_eq_sub)

/-- Hold the two outside spatial momenta fixed and expose one spatial coordinate of the loop. -/
@[expose] def sdSpatialLoop (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ)
    (x : ℝ) (t : Fin 3 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) (r.insertNth x s)]

private theorem sd_continuous_photon (P : Params) (hε : 0 < P.ε) (u : Fin 4) :
    Continuous (fun p => photonPropagator P.mγ P.Λ P.ε p u u) := by
  have hD (M : ℝ) : Continuous (propDenom M P.ε) := by
    unfold propDenom Minkowski.dot
    fun_prop
  simp only [photonPropagator_eq_sub]
  exact ((hD P.mγ).inv₀ (propDenom_ne_zero hε.ne')).sub
    ((hD P.Λ).inv₀ (propDenom_ne_zero hε.ne')) |>.const_mul _

private theorem sd_continuous_exterior_vol (P : Params) (hε : 0 < P.ε) (m : ℝ)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (s₀ s₁ : Fin 3 → ℝ) :
    Continuous (fun t : Fin 3 → ℝ =>
      sdExterior P m p q ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0] u α β) := by
  let ℓ (t : Fin 3 → ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0]
  have hℓ (i : Fin 3) : Continuous (fun t => ℓ t i) := by
    fin_cases i <;> simp [ℓ] <;> fun_prop
  have ha (i : Fin 3) : Continuous (fun t => sdAbsorbed q (ℓ t) i) := by
    fin_cases i
    · exact hℓ 0
    · exact hℓ 1
    · exact (continuous_const.sub (hℓ 0)).sub (hℓ 1)
  have hc₀ : Continuous (fun t => electronPropagator m P.ε (p + q - ℓ t 0)) :=
    (sd_continuous_propagator m P.ε hε).comp (continuous_const.sub (hℓ 0))
  have hc₁ : Continuous (fun t => electronPropagator m P.ε (p + sdAbsorbed q (ℓ t) 2)) :=
    (sd_continuous_propagator m P.ε hε).comp (continuous_const.add (ha 2))
  have hc : Continuous (fun t => (Dirac.gamma (u 0) *
        electronPropagator m P.ε (p + q - ℓ t 0) * Dirac.gamma (u 1) *
        electronPropagator m P.ε (p + sdAbsorbed q (ℓ t) 2) * Dirac.gamma (u 2)) α β) :=
    (((hc₀.const_mul _).mul_const _).mul hc₁ |>.mul_const _).matrix_elem α β
  exact (continuous_finsetProd _ fun i _ =>
    (sd_continuous_photon P hε (u i)).comp (ha i).neg).mul hc

private theorem sd_insertNth_affine (r : Fin 3) (s : Fin 2 → ℝ) (x : ℝ) :
    r.insertNth x s = r.insertNth 0 s + x • Pi.single r 1 := by
  funext j
  refine r.succAboveCases ?_ (fun i => ?_) j
  · simp [Fin.insertNth_apply_same]
  · simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private theorem sd_triangle_displaced (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ)
    (q : Fin 4 → ℝ) (o : Bool) (x : ℝ) (t : Fin 3 → ℝ) (j : Fin 3) :
    sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s x t) j =
      sdDisplacedTriangleMomentum o (q 0)
        (fun i => Fin.tail (sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s 0 0) i))
        (Pi.single r 1) t x j := by
  funext μ
  refine Fin.cases ?_ (fun k => ?_) μ
  · cases o <;> fin_cases j <;>
      simp [sdTriangleMomentum, sdSpatialLoop, sdTriangleEnergies, sdDisplacedTriangleMomentum]
  · cases o <;> fin_cases j <;>
      simp [sdTriangleMomentum, sdSpatialLoop, sdDisplacedTriangleMomentum,
        sd_insertNth_affine r s x, Fin.tail] <;> abel

theorem sd_raised_spatialDirection (r : Fin 3) :
    sdRaisedDirection r.succ = Fin.cons 0 (Pi.single r 1) := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;>
    simp [sdRaisedDirection, Minkowski.metric, Pi.single_apply]

private theorem sd_transport_triangle_integrals (x : ℝ)
    {A B C D : ℝ → (Fin 3 → ℝ) → ℂ}
    (eA : A = B) (eC : C = D)
    (h : Integrable (B x) ∧ Integrable (D x) ∧
      HasDerivAt (fun y => ∫ t, B y t) (∫ t, D x t) x) :
    Integrable (A x) ∧ Integrable (C x) ∧
      HasDerivAt (fun y => ∫ t, A y t) (∫ t, C x t) x := by
  rw [eA, eC]
  exact h

private theorem sd_hasDerivAt_triangleTerm_spatial (P : Params) (hε : 0 < P.ε) (m M : ℝ)
    (p q : Fin 4 → ℝ) (u : Fin 3 → Fin 4) (α β : Fin 4) (o : Bool)
    (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ) (x : ℝ) :
    let k (y : ℝ) (t : Fin 3 → ℝ) := sdSpatialLoop r s₀ s₁ s y t
    let V := sdRaisedDirection r.succ
    Integrable (fun t => sdTriangleTerm P m M p q u α β o (k x t)) ∧
      Integrable (fun t => sdTriangleTermDeriv P m M p q V u α β o (k x t)) ∧
      HasDerivAt (fun y => ∫ t, sdTriangleTerm P m M p q u α β o (k y t))
        (∫ t, sdTriangleTermDeriv P m M p q V u α β o (k x t)) x := by
  let E (t : Fin 3 → ℝ) :=
    sdExterior P m p q ![Fin.cons (t 0) s₀, Fin.cons (t 1) s₁, Fin.cons (t 2) 0] u α β
  obtain ⟨K, hK, hb⟩ := sd_exterior_energy_bound P hε m p q u α β s₀ s₁
  have he (y : ℝ) (t : Fin 3 → ℝ) :
      sdExterior P m p q (sdSpatialLoop r s₀ s₁ s y t) u α β = E t := rfl
  let k := sdSpatialLoop r s₀ s₁ s
  let k' := sdDisplacedTriangleMomentum o (q 0)
    (fun j => Fin.tail (sdTriangleMomentum o q (k 0 0) j)) (Pi.single r 1)
  let A := Dirac.gamma (u (if o then 1 else 0))
  let B := Dirac.gamma (u (if o then 0 else 1))
  let C := Dirac.gamma (u 2)
  have hk (y : ℝ) (t : Fin 3 → ℝ) : sdTriangleMomentum o q (k y t) = k' t y :=
    funext (sd_triangle_displaced r s₀ s₁ s q o y t)
  have eF : (fun y t => sdTriangleTerm P m M p q u α β o (k y t)) =
      fun y t => E t * sdTriangleWord A B C (electronPropagator M P.ε (k' t y 0))
        (electronPropagator M P.ε (k' t y 1)) (electronPropagator M P.ε (k' t y 2)) := by
    funext y t
    unfold sdTriangleTerm
    rw [he y t, hk y t]
  have eJ : (fun y t => sdTriangleTermDeriv P m M p q (sdRaisedDirection r.succ) u α β o (k y t)) =
      fun y t => E t * sdTriangleTangent M P.ε A B C (k' t y) (Fin.cons 0 (Pi.single r 1)) := by
    funext y t
    unfold sdTriangleTermDeriv
    rw [he y t, hk y t, sd_raised_spatialDirection]
  have h := sd_hasDerivAt_triangle_energyIntegral M P.ε hε
    (Dirac.gamma (u (if o then 1 else 0))) (Dirac.gamma (u (if o then 0 else 1)))
    (Dirac.gamma (u 2)) o (q 0)
    (fun j => Fin.tail (sdTriangleMomentum o q (sdSpatialLoop r s₀ s₁ s 0 0) j))
    (Pi.single r 1) x E (sd_continuous_exterior_vol P hε m p q u α β s₀ s₁) K hK
    (fun t => hb t 0)
  exact sd_transport_triangle_integrals x eF eJ h

private theorem sd_integral_triangleIndex_sum {F : Type*} [Fintype F] (c : F → ℂ) (K : ℂ)
    (W : Fin 4 → Fin 4 → Fin 4 → F → Bool → (Fin 3 → ℝ) → ℂ)
    (hW : ∀ a b d f o, Integrable (W a b d f o)) :
    (∫ t, K * ∑ a, ∑ b, ∑ d, ∑ f, c f * (W a b d f false t + W a b d f true t)) =
      K * ∑ a, ∑ b, ∑ d, ∑ f, c f * ((∫ t, W a b d f false t) + ∫ t, W a b d f true t) := by
  let U a b d f t := c f * (W a b d f false t + W a b d f true t)
  have hU (a b d : Fin 4) (f : F) : Integrable (U a b d f) :=
    ((hW a b d f false).add (hW a b d f true)).const_mul _
  rw [integral_const_mul]
  apply congrArg (K * ·)
  change (∫ t, ∑ a, ∑ b, ∑ d, ∑ f, U a b d f t) = _
  refine (integral_finsetSum Finset.univ (f := fun a t => ∑ b, ∑ d, ∑ f, U a b d f t)
    (fun a _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun d _ =>
      integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (integral_finsetSum Finset.univ (f := fun b t => ∑ d, ∑ f, U a b d f t)
    (fun b _ => integrable_finsetSum _ fun d _ =>
      integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (integral_finsetSum Finset.univ (f := fun d t => ∑ f, U a b d f t)
    (fun d _ => integrable_finsetSum _ fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  refine (integral_finsetSum Finset.univ (fun f _ => hU a b d f)).trans ?_
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [U, integral_const_mul, integral_add (hW a b d f false) (hW a b d f true)]

/-- Pass the model's spatial triangle derivative through the energy integral at fixed regulator. -/
theorem sd_hasDerivAt_modelTriangle_energy (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (hε : 0 < P.ε) (p q : Fin 4 → ℝ) (α β : Fin 4)
    (r : Fin 3) (s₀ s₁ : Fin 3 → ℝ) (s : Fin 2 → ℝ) (x : ℝ) :
    HasDerivAt (fun y => ∫ t, sdModelTriangle P Φ p q α β (sdSpatialLoop r s₀ s₁ s y t))
      (∫ t, sdModelTotalDerivative P Φ p q (sdRaisedDirection r.succ) α β
        (sdSpatialLoop r s₀ s₁ s x t)) x := by
  let k := sdSpatialLoop r s₀ s₁ s
  let F₀ a b d f o y t := sdTriangleTerm P (Φ.mass Φ.openLine) (Φ.mass f) p q ![b, a, d] α β o
    (k y t)
  let F₁ a b d f o y t := sdTriangleTermDeriv P (Φ.mass Φ.openLine) (Φ.mass f) p q
    (sdRaisedDirection r.succ) ![b, a, d] α β o (k y t)
  have H (a b d : Fin 4) (f : F) (o : Bool) (y : ℝ) :=
    sd_hasDerivAt_triangleTerm_spatial P hε (Φ.mass Φ.openLine) (Φ.mass f) p q
      ![b, a, d] α β o r s₀ s₁ s y
  have e₀ (y : ℝ) :=
    sd_integral_triangleIndex_sum (fun f => (Φ.coeff f : ℂ)) (sdModelNorm P)
      (fun a b d f o => F₀ a b d f o y) (fun a b d f o => (H a b d f o y).1)
  have e₁ :=
    sd_integral_triangleIndex_sum (fun f => (Φ.coeff f : ℂ)) (sdModelNorm P)
      (fun a b d f o => F₁ a b d f o x) (fun a b d f o => (H a b d f o x).2.1)
  simp_rw [sd_modelTriangle_sum, sd_modelTotalDerivative_sum P Φ hε]
  change HasDerivAt (fun y => ∫ t, sdModelNorm P * ∑ a, ∑ b, ∑ d, ∑ f, (Φ.coeff f : ℂ) *
      (F₀ a b d f false y t + F₀ a b d f true y t))
    (∫ t, sdModelNorm P * ∑ a, ∑ b, ∑ d, ∑ f, (Φ.coeff f : ℂ) *
      (F₁ a b d f false x t + F₁ a b d f true x t)) x
  simp only [e₀, e₁]
  exact HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
    HasDerivAt.fun_sum fun d _ => HasDerivAt.fun_sum fun f _ =>
      ((H a b d f false x).2.2.fun_add (H a b d f true x).2.2).const_mul _)

end QED.ChainProof.SetDNest

end
