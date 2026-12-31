module

public import QED.FourLoop.MuonTau.ShellShares.Radial

/-! Radial evaluation of a dressed rest integral, independent of the source of
its photon line. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex Filter Topology MeasureTheory

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Shares
open Dirac ChainProof.RepsIntBB PowerCounting
open ChainPilot ChainPilot.Marked.Coil
open ChainPilot.Mixed (Id Duo)
open ChainPilot.Marked.Coil.Panel.Ports.Single (units)
open PowerCounting.Frame (Mat)

noncomputable section

variable {P : Params} {M : CVec → Duo → ℂ} {q : ℂ → ℂ} {R : ℝ → ℝ} {c : ℝ}
variable {z : ℝ}

/-- The self-energy rest matrix element of a tame transverse insertion. -/
theorem selfBody_radial (hm : 0 < P.m) (hq : Tame q) (hM : Dressed M q)
    (hR : ∀ K : ℝ, 0 < K → (K : ℂ) * q K = ((c * R K : ℝ) : ℂ))
    (h₁ : -P.m < z) (h₂ : z < -(P.m / 2))
    (h : ∀ i j, Integrable (fun x : E 1 => selfBody P (still (-z)) M i j (along x))) :
    restOf (Matrix.of fun i j => (1 / I) * (zeta * ∫ x : E 1, selfBody P (still (-z)) M i j (along x))) =
      ((P.e ^ 2 / (8 * Real.pi ^ 2) * c * radial R P.m z : ℝ) : ℂ) := by
  have hw : |(-z)| < P.m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h₁, by linarith⟩
  have hs : (Matrix.of fun i j => (1 / I) * (zeta * ∫ x : E 1, selfBody P (still (-z)) M i j (along x))) =
      (1 / I * zeta) • Matrix.of fun i j => ∫ x : E 1, selfBody P (still (-z)) M i j (along x) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hs, rest_smul, rest_integral h]
  have he (x : E 1) : restOf (Matrix.of fun i j => selfBody P (still (-z)) M i j (along x)) =
      Mixed.norm 1 * P.e ^ 2 * selfRest q P.m (-z) (zeta * x 0 0) (Fin.tail (x 0)) := by
    rw [self_rest (hM x), closed_line, along_dot, along_time, selfRest, topAt, eden, div_eq_mul_inv]
    have hi : (I * P.e) ^ 2 * (1 / I) * (-I) = P.e ^ 2 := by
      field_simp
      rw [I_sq]
      ring
    linear_combination Mixed.norm 1 * (q (virt (zeta*x 0 0) (Fin.tail (x 0))) *
      ((-3*P.m*virt (zeta*x 0 0) (Fin.tail (x 0))+virt (zeta*x 0 0) (Fin.tail (x 0))*(-z:ℝ)+
        3*virt (zeta*x 0 0) (Fin.tail (x 0))*(zeta*x 0 0)-2*(-z:ℝ)*(zeta*x 0 0)^2)*
      (virt (zeta*x 0 0) (Fin.tail (x 0))+P.m^2-(-z:ℝ)^2-2*(-z:ℝ)*(zeta*x 0 0))⁻¹))*hi
  simp only [he]
  rw [integral_const_mul, one_loop fun x => selfRest q P.m (-z) (zeta*x 0) (Fin.tail x)]
  have hr := (self_rotates hq hw).euclid.2
  rw [self_value hq hm h₁ h₂ hR] at hr
  have hI := I_ne_zero
  calc _ = 1/I*(Mixed.norm 1*P.e^2)*
        (zeta*∫ x : Vec, selfRest q P.m (-z) (zeta*x 0) (Fin.tail x)) := by ring
    _ = _ := by
      rw [hr, Shares.norm_one]
      push_cast
      field_simp
      ring

/-- The vertex rest matrix element of a tame transverse insertion. -/
theorem vertexBody_radial (hm : 0 < P.m) (hq : Tame q) (hM : Dressed M q)
    (hR : ∀ K : ℝ, 0 < K → (K : ℂ) * q K = ((c * R K : ℝ) : ℂ))
    (h₁ : -P.m < z) (h₂ : z < -(P.m / 2))
    (h : ∀ i j, Integrable (fun x : E 1 => vertexBody P (still (-z)) M i j 0 (along x))) :
    restOf (Matrix.of fun i j => (1 / I) * (zeta * ∫ x : E 1, vertexBody P (still (-z)) M i j 0 (along x))) =
      ((-(P.e ^ 3 / (8 * Real.pi ^ 2) * c * radialD R P.m z) : ℝ) : ℂ) := by
  have hw : |(-z)| < P.m := by
    rw [abs_neg]
    exact abs_lt.mpr ⟨h₁, by linarith⟩
  have hs : (Matrix.of fun i j => (1 / I) * (zeta * ∫ x : E 1, vertexBody P (still (-z)) M i j 0 (along x))) =
      (1 / I * zeta) • Matrix.of fun i j => ∫ x : E 1, vertexBody P (still (-z)) M i j 0 (along x) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hs, rest_smul, rest_integral h]
  have he (x : E 1) : restOf (Matrix.of fun i j => vertexBody P (still (-z)) M i j 0 (along x)) =
      Mixed.norm 1 * P.e ^ 3 * vertRest q P.m (-z) (zeta * x 0 0) (Fin.tail (x 0)) := by
    rw [vertex_rest (hM x), closed_vertex, along_dot, along_time, vertRest, topAt, eden]
    have hi : (I * P.e) ^ 3 * (1 / I) ^ 2 * (-I) = P.e ^ 3 := by
      field_simp
      rw [I_sq]
      ring
    generalize virt (zeta*x 0 0) (Fin.tail (x 0)) = K
    generalize K+P.m^2-(-z:ℝ)^2-2*(-z:ℝ)*(zeta*x 0 0) = d
    linear_combination Mixed.norm 1*(q K*((K-2*(zeta*x 0 0)^2)/d+
      (-3*P.m*K+K*(-z:ℝ)+3*K*(zeta*x 0 0)-2*(-z:ℝ)*(zeta*x 0 0)^2)*
        (2*(-z:ℝ)+2*(zeta*x 0 0))/d^2))*hi
  simp only [he]
  rw [integral_const_mul, one_loop fun x => vertRest q P.m (-z) (zeta*x 0) (Fin.tail x)]
  have hr := (vert_rotates hq hw).euclid.2
  rw [vert_value hq hm h₁ h₂ hR] at hr
  have hI := I_ne_zero
  calc _ = 1/I*(Mixed.norm 1*P.e^3)*
        (zeta*∫ x : Vec, vertRest q P.m (-z) (zeta*x 0) (Fin.tail x)) := by ring
    _ = _ := by
      rw [hr, Shares.norm_one]
      push_cast
      field_simp
      ring

end
end QED.FourLoop.MuonTau

end
