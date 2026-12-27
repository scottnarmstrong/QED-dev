/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopRestB

/-!
# Group IV(b) in units of the mass of the loop

All momenta and masses are divided by the mass `M` of the loop. The external mass becomes `m / M`
and the photon regulators `μ / M`, `Λ / M`.

* `linkProj_scale`: the projection at the mass `M y` is the projection at the mass `y`;
* `openE_scale`, `lightE_scale`, `ringE_scale`: the powers of `M` of the open line, of the photons
  and of the loop.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl
open QED.OrderNine
open QED.ChainPilot.Mixed (Linear)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (axis linkProj)
open QED.ChainProof.SetECtProj (linkProj_eq_seLin)
open QED.ChainProof.SetEFixed (VertexFun)
open QED.FourLoop.SetThree (jet linkProj_jet)
open QED.FourLoop.InnerLight (toE realE realHom propAt photonAt sqC)

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- The projection in units of the mass `M`. -/
theorem linkProj_scale {M : ℝ} (hM : M ≠ 0) (y : ℝ) (A : VertexFun) :
    linkProj (M * y) A = linkProj y fun p' p => A (M • p') (M • p) := by
  have hP : restMomentum (M * y) = M • restMomentum y := by
    funext μ; fin_cases μ <;> simp [restMomentum]
  rw [linkProj_jet y]
  refine linkProj_eq_seLin (fun μ i j => ?_) fun a μ i j => ?_
  · rw [hP]; rfl
  · let g (t : ℝ) : ℂ := A (M • (restMomentum y + (t / 2) • axis a))
      (M • (restMomentum y - (t / 2) • axis a)) μ i j
    have h (t : ℝ) : A (restMomentum (M * y) + (t / 2) • axis a)
        (restMomentum (M * y) - (t / 2) • axis a) μ i j = g (M⁻¹ * t) := by
      have e : M * (M⁻¹ * t / 2) = t / 2 := by field_simp
      simp only [g, hP, smul_add, smul_sub, smul_smul, e]
    simp only [h]
    change ((M * y : ℝ) : ℂ) * _ = (y : ℂ) * deriv g 0
    rw [deriv_comp_mul_left, mul_zero, Complex.real_smul]
    have : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
    push_cast
    field_simp

variable {M : ℝ}

theorem realE_scale (M : ℝ) (v : Fin 4 → ℝ) : realE (M • v) = (M : ℂ) • realE v := by
  funext μ
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [realE, toE, mul_left_comm]
  · simp [realE, toE]

theorem castE_scale (M : ℝ) (v : Fin 4 → ℝ) : castE (M • v) = (M : ℂ) • castE v := by
  funext μ; simp [castE]

theorem formE_scale {l : ℕ} (x : ℂ) (q' q : Fin 4 → ℂ) (z : Fin l → Fin 4 → ℂ) (c : Linear l) :
    formE (x • q') (x • q) (fun j => x • z j) c = x • formE q' q z c := by
  simp only [formE_apply, smul_add, Finset.smul_sum, smul_comm x]

private theorem sqC_scale (x : ℂ) (v : Fin 4 → ℂ) : sqC (x • v) = x ^ 2 * sqC v := by
  simp only [sqC, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem propAt_scale (hM : M ≠ 0) (y : ℝ) (v : Fin 4 → ℂ) :
    propAt (M * y) (massAt (M * y) 0) ((M : ℂ) • v) = (M : ℂ)⁻¹ • propAt y (massAt y 0) v := by
  have h : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  have e1 : numE (M * y) ((M : ℂ) • v) = (M : ℂ) • numE y v := by
    simp only [numE, slashE, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sub, Finset.smul_sum,
      ofReal_mul]
  have e2 : sqC ((M : ℂ) • v) + massAt (M * y) 0 = (M : ℂ) ^ 2 * (sqC v + massAt y 0) := by
    rw [sqC_scale, massAt, massAt]; push_cast; ring
  rw [propAt, propAt, e1, e2, smul_smul, smul_smul, mul_inv]
  congr 1
  field_simp

theorem photonAt_scale (M μ Λ : ℝ) (v : Fin 4 → ℂ) :
    photonAt (M * μ) (M * Λ) 0 (sqC ((M : ℂ) • v)) = ((M : ℂ) ^ 2)⁻¹ * photonAt μ Λ 0 (sqC v) := by
  have e (x : ℝ) : (M : ℂ) ^ 2 * sqC v + ((((M * x) ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) =
      (M : ℂ) ^ 2 * (sqC v + (((x ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I)) := by
    push_cast; ring
  rw [photonAt, photonAt, sqC_scale, e, e, mul_inv, mul_inv, mul_sub]

theorem openE_scale (hM : M ≠ 0) (y : ℝ) (q' k₁ k₃ : Fin 4 → ℂ) (a : Fin 3 → Fin 4) :
    openE (M * y) (massAt (M * y) 0) ((M : ℂ) • q') ((M : ℂ) • k₁) ((M : ℂ) • k₃) a =
      ((M : ℂ) ^ 2)⁻¹ • openE y (massAt y 0) q' k₁ k₃ a := by
  simp only [openE, ← smul_sub, propAt_scale hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [pow_two, mul_inv]

theorem lightE_scale (M μ Λ : ℝ) (Δ k₁ k₃ : Fin 4 → ℂ) :
    lightE (M * μ) (M * Λ) 0 ((M : ℂ) • Δ) ((M : ℂ) • k₁) ((M : ℂ) • k₃) =
      ((M : ℂ) ^ 6)⁻¹ * lightE μ Λ 0 Δ k₁ k₃ := by
  simp only [lightE, ← smul_sub, photonAt_scale]
  field_simp

theorem ringE_scale (hM : M ≠ 0) (H : Host) (Δ : Fin 4 → ℂ) (z : Fin H.l → Fin 4 → ℂ)
    (d : Fin H.b → Fin 4) (u : Fin 4) :
    ringE H M (massAt M 0) ((M : ℂ) • Δ) (fun j => (M : ℂ) • z j) d u =
      ((M : ℂ) ^ (H.c + 1))⁻¹ * ringE H 1 (massAt 1 0) Δ z d u := by
  have h (j : Fin (H.c + 1)) : propAt M (massAt M 0)
      (formE ((M : ℂ) • Δ) 0 (fun j => (M : ℂ) • z j) (H.ring j)) =
        (M : ℂ)⁻¹ • propAt 1 (massAt 1 0) (formE Δ 0 z (H.ring j)) := by
    have h0 : (0 : Fin 4 → ℂ) = (M : ℂ) • 0 := by simp
    conv_lhs => rw [h0, formE_scale]
    simpa using propAt_scale hM 1 (formE Δ 0 z (H.ring j))
  have h1 := ringProd_smul_smul (fun _ : Fin (H.c + 1) => 1) (M : ℂ)⁻¹
    (fun j => siteE u d (H.ringRule j)) fun j => propAt 1 (massAt 1 0) (formE Δ 0 z (H.ring j))
  simp only [one_smul, Finset.prod_const_one, one_mul] at h1
  simp only [ringE, h]
  rw [h1, Matrix.trace_smul, smul_eq_mul, inv_pow]

end QED.FourLoop.LoopB

end
