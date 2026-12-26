/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleTrace

/-!
# From the signed regulated amplitude to the product of vacuum polarizations

No interchange of integration with a sum over Pauli–Villars flavors is
used. All the identities in this module hold pointwise.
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

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}

def norm4 := (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹

theorem bubble_eq (P : Params) (k q : Vec) (a : Pair) :
    vacuumPolarizationIntegrand P P.ε k q a.1 a.2 =
      (-1)*norm4 * ∑ f, (P.loopCoeff f : ℂ) * closedLoop P k q a f := by
  unfold vacuumPolarizationIntegrand closedLoop norm4
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

theorem all_bubbles (P : Params) (ℓ : Fin (n+1) → Vec) (b : Fin n → Pair) :
    bubbles P b ℓ = (-1)^n * norm4^n * ∑ f : Fin n → Fin 3,
      ((∏ r, P.loopCoeff (f r) : ℝ) : ℂ) * ∏ r, closedLoop P (ℓ 0) (ℓ r.succ) (b r) (f r) := by
  simp only [bubbles,bubble_eq,Finset.prod_mul_distrib,Fintype.prod_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,ofReal_prod]

theorem move {ι : Type} [Fintype ι] (F : ι → Index → Index → Assign → ℂ) :
    (∑ f, ∑ u, ∑ v, ∑ a, F f u v a) = ∑ u, ∑ v, ∑ a, ∑ f, F f u v a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace Valid
variable (h : Valid X S)
include h

theorem traced (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec) (μ i j : Index) (f : Fin n → Fin 3) :
    contractionAmplitude₂ P C (h.flav f) (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
        (fun _ => i) (fun _ => j) (fun _ => μ) =
      ∑ u, ∑ v, ∑ a : Assign,
        op P p' p (ℓ 0) μ i j u v * ((1/I)^4 * strand (prop P P.ε (ℓ 0)) u v a) *
        counter P (a ∘ S.ct) (ℓ 0) * ∏ r, closedLoop P (ℓ 0) (ℓ r.succ) (a (S.bubble r)) (f r) := by
  unfold contractionAmplitude₂
  rw [h.constrain]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [← factor_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [h.vertex_product,h.electron_product,h.photon_lines]

theorem integrand (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec) (μ i j : Index) :
    (-1:ℂ)^n * ((((2 * Real.pi) ^ (4 * (n+1)) : ℝ) : ℂ)⁻¹ *
      regulatedAmplitude₂ P C (fun _ => p) (fun _ => p'-p) (h.mom p' p ℓ)
        (fun _ => i) (fun _ => j) (fun _ => μ)) = raw P S p' p μ i j ℓ := by
  classical
  have hpow : (((2 * Real.pi) ^ (4 * (n+1)) : ℝ) : ℂ)⁻¹ = norm4^n * norm4 := by
    rw [pow_mul,ofReal_pow,← inv_pow, pow_succ]
    rfl
  rw [hpow,regulatedAmplitude₂,h.sum_flav]
  simp only [h.weight,h.traced,Finset.mul_sum]
  rw [move,raw]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [all_bubbles]
  simp only [Finset.mul_sum,Finset.sum_mul,Function.comp_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold op kap norm4
  ring
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
