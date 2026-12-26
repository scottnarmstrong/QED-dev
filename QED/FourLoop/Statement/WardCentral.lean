/-
Released under Apache 2.0.
-/
module


public import QED.FourLoop.Statement.WardAverage
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From two estimates on the marked sum to every charge sandwich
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

def alongS (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (p v : Vec) (u w : Spin) (t : ℝ) :=
  Sigma P Φ D n f u w (p + t • v)

def alongV (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (p v : Vec) (u w : Spin) (t ε : ℝ) :=
  contract v (Vtx P Φ D n f u w (p + t • v) p ε)

def Central (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ) (f : F) :=
  ∀ p : Vec, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 →
    ∀ u w : Spin, slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
      w ᵥ* slash p = -((Φ.mass f : ℂ) • w) →
        ∀ v : Vec, v = p ∨ Minkowski.dot p v = 0 →
          Vanishes P.e (alongS P Φ D n f p v u w) (alongV P Φ D n f p v u w) ∧
          Nearby (alongV P Φ D n f p v u w)

theorem Central.along (h : Central P Φ D n f) (hs : SelfData P Φ D n f s a)
    (hm : 0 < Φ.mass f) (hp : Minkowski.dot p p = -Φ.mass f^2) (hp0 : 0 < p 0)
    (hu : slash p *ᵥ u = -((Φ.mass f : ℂ) • u))
    (hw : w ᵥ* slash p = -((Φ.mass f : ℂ) • w))
    (v : Vec) (hv : v = p ∨ Minkowski.dot p v = 0) :
    Tendsto (fun ε => contract v (Vtx P Φ D n f u w p p ε)) (𝓝[>] 0)
      (𝓝 (-((P.e*a:ℝ):ℂ) * contract v (fun μ => sand u w (gamma μ)))) := by
  obtain ⟨r,hr,A,B,hlim,_,hd⟩ := hs
  obtain ⟨hrm,hn⟩ := h p hp hp0 u w hu hw v hv
  let g := fun t : ℝ => sand u w (shape A B (Φ.mass f) (p+t • v))
  have hg : ∀ᶠ t in 𝓝 0,
      Tendsto (alongS P Φ D n f p v u w t) (𝓝[>] 0) (𝓝 (g t)) := by
    filter_upwards [ray_near p v hm hp hr] with t ht
    exact sand_lim (A:= fun ε => selfEnergyPart {P with ε} Φ D f n (p+t • v)) (hlim _ ht) u w
  rw [gamma_contract]
  have h0 : alongV P Φ D n f p v u w 0 =
      (fun ε => contract v (Vtx P Φ D n f u w p p ε)) := by funext ε; simp [alongV]
  rw [←h0]
  apply hrm.transfer hg hn
  dsimp only [g]
  rcases hv with rfl|ht
  · apply average_deriv
    simp_rw [radial A B hp hu]
    rw [sand,hu,dotProduct_neg,dotProduct_smul,smul_eq_mul]
    convert shell_deriv hd P.e u w using 1
    push_cast
    ring
  · rw [tangent_spin hm ht hu hw,mul_zero]
    exact tendsto_const_nhds.congr (fun t => (average_even
      (S:=fun t => -(P.e:ℂ) * sand u w (shape A B (Φ.mass f) (p+t • v)))
      (fun t => by rw [tangent_even A B hm ht hu hw]) t).symm)

theorem Central.charge (h : Central P Φ D n f) (hs : SelfData P Φ D n f s a)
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

end
end QED.Numerical.Level.Ward
end
