/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.LevelInputs
public import QED.Algebra.Contraction
public import QED.Algebra.Dirac

/-!
# A sufficient Ward identity at nonzero transfer

No differentiation of an integral is assumed. First take the prescription
limit on both sides at each fixed t. If the resulting contracted vertex
is continuous at t = 0 and the difference identity holds in a punctured
neighbourhood, it supplies the derivative of the limiting self-energy.
The identity itself remains a graph and integration problem.
-/

@[expose] public section

open Complex Filter Topology Matrix QED.Dirac
open QED.Graded QED.GradedProof.GEx2
open QED.WickModel (Params)
namespace QED.Numerical.Level.Ward
noncomputable section

abbrev Vec := Fin 4 → ℝ
abbrev Spin := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def sand (u w : Spin) (M : Mat) := w ⬝ᵥ (M *ᵥ u)
def contract (r : Vec) (A : Fin 4 → ℂ) := ∑ μ, (Minkowski.lower r μ : ℂ) * A μ

variable {F : Type} [Fintype F] [DecidableEq F]

def Sigma (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (u w : Spin) (p : Vec) (ε : ℝ) :=
  sand u w (selfEnergyPart {P with ε} Φ D f n p)

def Vtx (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) (u w : Spin) (p' p : Vec) (ε : ℝ) (μ : Fin 4) :=
  sand u w (vertexPart {P with ε} Φ D f n p' p μ)

def Difference (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) : Prop :=
  ∀ p : Vec, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 →
    ∀ u w : Spin, slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
      w ᵥ* slash p = -((Φ.mass f : ℂ) • w) →
        ∀ r : Vec, ∃ S V : ℝ → ℂ,
          (∀ᶠ t in 𝓝 0,
            Tendsto (Sigma P Φ D n f u w (p + t • r)) (𝓝[>] 0) (𝓝 (S t)) ∧
            Tendsto (fun ε => contract r (Vtx P Φ D n f u w (p + t • r) p ε))
              (𝓝[>] 0) (𝓝 (V t))) ∧
          (∀ᶠ t in 𝓝[≠] 0, t • V t = -(P.e:ℂ) * (S t - S 0)) ∧ ContinuousAt V 0

/-- Alternative input when a calculation already includes the derivative.
Only the radial and tangent directions will be used. -/
def Ray (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (n : ℕ)
    (f : F) : Prop :=
  ∀ p : Vec, Minkowski.dot p p = -Φ.mass f ^ 2 → 0 < p 0 →
    ∀ u w : Spin, slash p *ᵥ u = -((Φ.mass f : ℂ) • u) →
      w ᵥ* slash p = -((Φ.mass f : ℂ) • w) →
        ∀ r : Vec, r = p ∨ Minkowski.dot p r = 0 → ∃ (S : ℝ → ℂ) (d : ℂ),
          (∀ᶠ t in 𝓝 0, Tendsto (Sigma P Φ D n f u w (p + t • r)) (𝓝[>] 0) (𝓝 (S t))) ∧
          HasDerivAt (fun t => -(P.e:ℂ) * S t) d 0 ∧
          Tendsto (fun ε => contract r (Vtx P Φ D n f u w p p ε)) (𝓝[>] 0) (𝓝 d)

variable {P : Params} {Φ : Lepton.Flavors F} {D : Counterterms F} {n : ℕ} {f : F}

theorem Difference.ray (h : Difference P Φ D n f) : Ray P Φ D n f := by
  intro p hp hp0 u w hu hw r _
  obtain ⟨S,V,hsv,he,hc⟩ := h p hp hp0 u w hu hw r
  refine ⟨S,V 0,hsv.mono fun _ hh => hh.1,?_,?_⟩
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,he] with t (ht : t ≠ 0) ht'
    rw [zero_add,← mul_sub,← ht',inv_smul_smul₀ ht]
  · simpa using hsv.self_of_nhds.2

theorem sand_lim {A : ℝ → Mat} {B : Mat}
    (h : ∀ i j, Tendsto (fun ε => A ε i j) (𝓝[>] 0) (𝓝 (B i j))) (u w : Spin) :
    Tendsto (fun ε => sand u w (A ε)) (𝓝[>] 0) (𝓝 (sand u w B)) := by
  simp only [sand,Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_finsetSum _ fun j _ => (h i j).mul_const (u j)).const_mul (w i)

theorem dot_ray (p v : Vec) (t : ℝ) :
    Minkowski.dot (p+t • v) (p+t • v) =
      Minkowski.dot p p + 2 * t * Minkowski.dot p v + t^2 * Minkowski.dot v v := by
  simp only [Minkowski.dot_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem ray_near (p v : Vec) {M r : ℝ} (hm : 0 < M)
    (hp : Minkowski.dot p p = -M^2) (hr : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝 0, -(M+r)^2 < Minkowski.dot (p+t • v) (p+t • v) := by
  simp only [dot_ray,hp]
  have hc : Continuous fun t : ℝ => -M^2 + 2*t*Minkowski.dot p v +
      t^2*Minkowski.dot v v := by fun_prop
  exact (hc.tendsto 0).eventually (lt_mem_nhds (by simp; nlinarith))

end
end QED.Numerical.Level.Ward
end
