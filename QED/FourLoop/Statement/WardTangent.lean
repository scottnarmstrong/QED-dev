/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.WardRay

/-!
# Resolving the spinor matrix element into radial and tangent parts

On a tangent line the limiting self-energy between shell spinors is even.
No derivative of A or B separately is needed in this argument.
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

variable {p v : Vec} {u w : Spin} {m : ℝ}

theorem tangent_spin (hm : 0 < m) (hv : Minkowski.dot p v = 0)
    (hu : slash p *ᵥ u = -((m:ℂ) • u)) (hw : w ᵥ* slash p = -((m:ℂ) • w)) :
    sand u w (slash v) = 0 := by
  have hh := congrArg (sand u w) (slash_anticomm p v)
  simp only [sand,hv,mul_zero,Complex.ofReal_zero,zero_smul,zero_mulVec,dotProduct_zero,
    Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,hu] at hh
  rw [Matrix.dotProduct_mulVec w (slash p),hw] at hh
  simp only [neg_dotProduct,smul_dotProduct,mulVec_neg,mulVec_smul,
    dotProduct_neg,dotProduct_smul,smul_eq_mul] at hh
  have h0 : (-2 * (m:ℂ)) * (w ⬝ᵥ (slash v *ᵥ u)) = 0 := by linear_combination hh
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr hm.ne'))

theorem gamma_contract (v : Vec) (u w : Spin) :
    contract v (fun μ => sand u w (gamma μ)) = sand u w (slash v) := by
  simp only [contract,sand,slash,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,
    dotProduct_smul,smul_eq_mul]

def shape (A B : ℝ → ℂ) (m : ℝ) (p : Vec) : Mat :=
  A (Minkowski.dot p p) • slash p + (B (Minkowski.dot p p)*m) • (1:Mat)

theorem tangent_even (A B : ℝ → ℂ) (hm : 0 < m) (hv : Minkowski.dot p v = 0)
    (hu : slash p *ᵥ u = -((m:ℂ) • u)) (hw : w ᵥ* slash p = -((m:ℂ) • w)) (t : ℝ) :
    sand u w (shape A B m (p+ -t • v)) = sand u w (shape A B m (p+t • v)) := by
  have ha := tangent_spin hm hv hu hw
  unfold sand at ha
  simp only [sand,shape,dot_ray,hv,mul_zero,neg_sq,slash_add,slash_smul,Matrix.add_mulVec,
    Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,ha,smul_zero]

theorem radial (A B : ℝ → ℂ) (hp : Minkowski.dot p p = -m^2)
    (hu : slash p *ᵥ u = -((m:ℂ) • u)) (w : Spin) (t : ℝ) :
    sand u w (shape A B m (p+t • p)) = shellFun A B m (-m - m*t) * (w ⬝ᵥ u) := by
  have h : Minkowski.dot (p+t • p) (p+t • p) = -(-m-m*t)^2 := by rw [dot_ray,hp];ring
  simp only [shape,sand,h,shellFun,slash_add,slash_smul,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,hu,dotProduct_smul,dotProduct_add,dotProduct_neg,smul_eq_mul]
  push_cast
  ring

theorem even_deriv {f : ℝ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (he : ∀ᶠ t in 𝓝 0, f (-t) = f t) : d = 0 := by
  have h0 : HasDerivAt f d (-(0:ℝ)) := by simpa
  have h : HasDerivAt f (-d) 0 := by
    have h1 := h0.scomp 0 (hasDerivAt_id' (0:ℝ)).neg
    simp only [neg_smul,one_smul] at h1
    exact h1.congr_of_eventuallyEq (he.mono fun t ht => ht.symm)
  exact neg_eq_self.mp (h.unique hd)

theorem shell_deriv {A B : ℝ → ℂ} {a : ℝ} (hd : HasDerivAt (shellFun A B m) (a:ℂ) (-m))
    (e : ℝ) (u w : Spin) :
    HasDerivAt (fun t => -(e:ℂ) * (shellFun A B m (-m-m*t) * (w ⬝ᵥ u)))
       (-(e:ℂ) * ((-(m:ℂ) * (a:ℂ)) * (w ⬝ᵥ u))) 0 := by
  have ht : HasDerivAt (fun t : ℝ => -m-m*t) (-m) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul m).const_sub (-m)
  have hx : HasDerivAt (shellFun A B m) (a:ℂ) (-m-m*0) := by simpa
  have h1 := hx.scomp 0 ht
  simp only [Complex.real_smul,Complex.ofReal_neg] at h1
  exact (h1.mul_const (w ⬝ᵥ u)).const_mul (-(e:ℂ))

end
end QED.Numerical.Level.Ward
end
