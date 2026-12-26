/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.WardTangent

/-!
# Extracting the charge from the slope

The Ward identity for the radial direction and the tangents fixes every
component of the on-shell vertex between shell spinors, even if the two
self-energy form factors are not known to be individually differentiable.
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

variable {F : Type} [Fintype F] [DecidableEq F]
variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {n : ℕ} {f : F}
variable {s a : ℝ} {p : Vec} {u w : Spin}

def axis (μ : Fin 4) : Vec := fun ν => Minkowski.metric ν μ

theorem contract_axis (μ : Fin 4) (A : Fin 4 → ℂ) : contract (axis μ) A = A μ := by
  simp [contract,axis,Minkowski.lower,Minkowski.metric_mul_metric,apply_ite Complex.ofReal,ite_mul]

theorem contract_add (r v : Vec) (c : ℝ) (A : Fin 4 → ℂ) :
    contract (r + c • v) A = contract r A + (c:ℂ)*contract v A := by
  simp only [contract,Minkowski.lower,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Complex.ofReal_add,add_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [← mul_assoc]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

omit [Fintype F] [DecidableEq F] in
theorem tangent_exists (hm : 0 < Φ.mass f)
    (hp : Minkowski.dot p p = -Φ.mass f^2) (r : Vec) :
    ∃ c : ℝ, Minkowski.dot p (r + c • p) = 0 := by
  refine ⟨Minkowski.dot p r / (Φ.mass f)^2,?_⟩
  have hl : ∀ c : ℝ, Minkowski.dot p (r+c • p) = Minkowski.dot p r + c*Minkowski.dot p p := by
    intro c
    simp only [Minkowski.dot_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hl,hp]
  field_simp
  ring

theorem Ray.along (h : Ray P Φ D n f) (hs : SelfData P Φ D n f s a)
    (hm : 0 < Φ.mass f) (hp : Minkowski.dot p p = -Φ.mass f^2) (hp0 : 0 < p 0)
    (hu : slash p *ᵥ u = -((Φ.mass f : ℂ) • u))
    (hw : w ᵥ* slash p = -((Φ.mass f : ℂ) • w))
    (v : Vec) (hv : v = p ∨ Minkowski.dot p v = 0) :
    Tendsto (fun ε => contract v (Vtx P Φ D n f u w p p ε)) (𝓝[>] 0)
      (𝓝 (-((P.e*a:ℝ):ℂ) * contract v (fun μ => sand u w (gamma μ)))) := by
  obtain ⟨r,hr,A,B,hlim,_,hd⟩ := hs
  obtain ⟨S,d,ht,hD,hV⟩ := h p hp hp0 u w hu hw v hv
  have hx : ∀ᶠ t in 𝓝 0, S t = sand u w (shape A B (Φ.mass f) (p+t • v)) := by
    filter_upwards [ht,ray_near p v hm hp hr] with t hh hk
    exact tendsto_nhds_unique hh (sand_lim
      (A:=fun ε => selfEnergyPart { P with ε } Φ D f n (p+t • v)) (hlim _ hk) u w)
  rw [gamma_contract]
  have he : d = -((P.e*a:ℝ):ℂ) * sand u w (slash v) := by
    rcases hv with rfl|htan
    · have hr := (shell_deriv hd P.e u w).congr_of_eventuallyEq
        (f₁:=fun t => -(P.e:ℂ) * S t) (by
          filter_upwards [hx] with t hh
          rw [hh,radial A B hp hu])
      rw [hD.unique hr,sand,hu,dotProduct_neg,dotProduct_smul,smul_eq_mul]
      push_cast
      ring
    · have nh : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).neg
      rw [tangent_spin hm htan hu hw,mul_zero]
      apply even_deriv hD
      filter_upwards [hx,nh.eventually hx] with t ht₁ ht₂
      rw [ht₁,ht₂,tangent_even A B hm htan hu hw]
  rwa [← he]

theorem Ray.charge (h : Ray P Φ D n f) (hs : SelfData P Φ D n f s a)
    (hm : 0 < Φ.mass f) : ChargeData P Φ D n f (-(P.e*a)) := by
  intro p hp hp0 μ u w hu hw
  obtain ⟨c,hc⟩ := tangent_exists hm hp (axis μ)
  have ht := h.along hs hm hp hp0 hu hw _ (.inr hc)
  have hr := h.along hs hm hp hp0 hu hw p (.inl rfl)
  have hl := ht.sub (hr.const_mul (c:ℂ))
  simp only [contract_add,contract_axis,add_sub_cancel_right] at hl
  have he : ∀ x y : ℂ, -((P.e*a:ℝ):ℂ)*(x+c*y) - c*(-((P.e*a:ℝ):ℂ)*y) =
      ((-(P.e*a):ℝ):ℂ)*x := by intro x y;push_cast;ring
  rw [he] at hl
  exact hl

theorem Difference.charge (h : Difference P Φ D n f) (hs : SelfData P Φ D n f s a)
    (hm : 0 < Φ.mass f) : ChargeData P Φ D n f (-(P.e*a)) :=
  h.ray.charge hs hm

end
end QED.Numerical.Level.Ward
end
