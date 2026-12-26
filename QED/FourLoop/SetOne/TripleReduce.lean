/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleShapes

/-!
# Summing the integrable monomials of a routed chain
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.TwoLoop QED.TwoLoop.NestedVP QED.ChainProof.RepsIntBB

variable {n d : ℕ}

structure Reduces (f : (Fin n → Vec) → ℂ) (g : Vec → ℂ) : Prop where
  joint : jointEnergyFirstIntegrable n f
  outer : IntegrableD g
  value : jointEnergyFirstIntegral n f = energyFirstIntegral g

theorem Reduces.mul {f : (Fin n → Vec) → ℂ} {g : Vec → ℂ} (h : Reduces f g) (c : ℂ) :
    Reduces (fun k => c * f k) (fun k => c*g k) := by
  refine ⟨⟨fun v => (h.joint.1 v).const_mul _,?_⟩,h.outer.const_mul c,?_⟩
  · simp only [integral_const_mul]
    exact h.joint.2.const_mul _
  unfold jointEnergyFirstIntegral energyFirstIntegral
  simp only [integral_const_mul]
  exact congrArg (c*·) h.value

theorem Reduces.sum {ι : Type} [Fintype ι] {f : ι → (Fin n → Vec) → ℂ} {g : ι → Vec → ℂ}
    (h : ∀ i, Reduces (f i) (g i)) :
    Reduces (fun k => ∑ i, f i k) (fun k => ∑ i, g i k) := by
  have hin (v : Fin n → Spatial) :
      (∫ t : Fin n → ℝ, ∑ i, f i fun s => (Fin.cons (t s) (v s) : Vec)) =
        ∑ i, ∫ t : Fin n → ℝ, f i fun s => (Fin.cons (t s) (v s) : Vec) :=
    integral_finsetSum _ fun i _ => (h i).joint.1 v
  refine ⟨⟨fun v => integrable_finsetSum _ fun i _ => (h i).joint.1 v,?_⟩,
    IntegrableD.finsetSum _ fun i _ => (h i).outer,?_⟩
  · simp_rw [hin]
    exact integrable_finsetSum _ fun i _ => (h i).joint.2
  rw [energyFirstIntegral_finsetSum _ _ fun i _ => (h i).outer]
  unfold jointEnergyFirstIntegral
  simp_rw [hin]
  rw [integral_finsetSum _ fun i _ => (h i).joint.2]
  exact Finset.sum_congr rfl fun i _ => (h i).value

def spinor (P : Params) (p' p k : Vec) (μ i j u v : Index) : ℂ :=
  (gamma v * electronPropagator P.m P.ε (p'-k) * gamma μ *
    electronPropagator P.m P.ε (p-k) * gamma u) i j

def outerPart (P : Params) (p' p k : Vec) (μ i j u v : Index) (b : Fin d → Pair) : ℂ :=
  spinor P p' p k μ i j u v * photonScalar P.mγ P.Λ P.ε k ^ 4 * counter P b k

def bubbles (P : Params) (b : Fin n → Pair) (ℓ : Fin (n+1) → Vec) :=
  ∏ i, vacuumPolarizationIntegrand P P.ε (ℓ 0) (ℓ i.succ) (b i).1 (b i).2

def done (P : Params) (b : Fin n → Pair) (k : Vec) :=
  ∏ i, HCLimit.piEps P k (b i)

theorem components (P : Params) (hp : Energy.Regular P) (p' p : Vec) (μ i j u v : Index)
    (a : Fin n → Pair) (b : Fin d → Pair) (hs : n+d=3) :
    Reduces (fun ℓ => outerPart P p' p (ℓ 0) μ i j u v b * bubbles P a ℓ)
      (fun k => outerPart P p' p k μ i j u v b * done P a k) := by
  let cfg : (Fin d → Option Pair) → Energy.Data n (2*d) := fun x =>
    ⟨p,p'-p,i,j,μ,u,v,mono b x,fun i => (a i).1,fun i => (a i).2⟩
  let c : (Fin d → Option Pair) → ℂ := fun x => ∏ i, co P (b i) (x i)
  have hh (x) : Reduces (Energy.realTerm (cfg x) P 4) (Energy.reduced (cfg x) P 4) := by
    have t := Energy.chain_reduction P hp n d (cfg x) (by omega)
    rw [show n+d+1=4 by omega] at t
    exact ⟨t.1,t.2.1,t.2.2⟩
  have he (k) : outerPart P p' p k μ i j u v b =
      ∑ x, c x * Energy.outer (cfg x) P 4 k := by
    rw [outerPart,polynomial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Energy.outer,Energy.spin_outer,Energy.delta_photon,photonPropagator_eq_metric_mul,
      show Minkowski.metric 1 1 = 1 by rfl,ofReal_one,one_mul,spinor,outerChain,cfg,c,
      show p + (p'-p) = p' by abel]
    unfold cv
    ring
  have h1 : (fun ℓ => outerPart P p' p (ℓ 0) μ i j u v b * bubbles P a ℓ) =
      (fun ℓ => ∑ x, c x * Energy.realTerm (cfg x) P 4 ℓ) := by
    funext ℓ
    rw [he,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Energy.realTerm, Energy.term,Energy.outer,Function.comp_apply,bubbles,vpC_cv,cfg]
    ring
  have h2 : (fun k => outerPart P p' p k μ i j u v b * done P a k) =
      (fun k => ∑ x, c x * Energy.reduced (cfg x) P 4 k) := by
    funext k
    rw [he,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Energy.reduced,Energy.indices,done,cfg]
    ring
  rw [h1,h2]
  exact Reduces.sum fun x => (hh x).mul (c x)

end
end QED.ChainPilot.Spectral
end
