/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleRoute
public import QED.TwoLoop.IntegrableOrderFiveTransfer

/-!
# Absolute convergence of both stages in the original routing

This is the analogue of HC₀ for three insertions. At positive prescription
and with both Pauli–Villars cancellations the proof does not need any mass
hierarchy or on-shell restriction.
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

open QED.TwoLoop QED.TwoLoop.NestedVP QED.ChainProof.RepsIntBB
variable {X : Data C n d}

theorem jint_scale {f : (Fin n → Vec) → ℂ} (c : ℂ) (h : jointEnergyFirstIntegrable n f) :
    jointEnergyFirstIntegrable n (fun k => c * f k) := by
  refine ⟨fun v => (h.1 v).const_mul _,?_⟩
  simp only [integral_const_mul]
  exact h.2.const_mul _

theorem jint_sum {ι : Type} [Fintype ι] {f : ι → (Fin n → Vec) → ℂ}
    (h : ∀ i, jointEnergyFirstIntegrable n (f i)) :
    jointEnergyFirstIntegrable n (fun k => ∑ i, f i k) := by
  have hin (v : Fin n → Spatial) :
      (∫ t : Fin n → ℝ, ∑ i, f i fun s => (Fin.cons (t s) (v s) : Vec)) =
        ∑ i, ∫ t : Fin n → ℝ, f i fun s => (Fin.cons (t s) (v s) : Vec) :=
    integral_finsetSum _ fun i _ => (h i).1 v
  refine ⟨fun v => integrable_finsetSum _ fun i _ => (h i).1 v,?_⟩
  simp_rw [hin]
  exact integrable_finsetSum _ fun i _ => (h i).2

variable (P : Params) (hε : 0 < P.ε) (ha : 1 + P.c₁ + P.c₂ = 0)
  (hb : P.m^2 + P.c₁*P.M₁^2 + P.c₂*P.M₂^2 = 0)
include hε ha hb

theorem jint_components (p' p : Vec) (μ i j u v : Index)
    (a : Fin n → Pair) (b : Fin d → Pair) (hs : n+d=3) :
    jointEnergyFirstIntegrable (n+1)
      (fun ℓ => outerPart P p' p (ℓ 0) μ i j u v b * bubbles P a ℓ) := by
  let cfg : (Fin d → Option Pair) → Energy.Data n (2*d) := fun x =>
    ⟨p,p'-p,i,j,μ,u,v,mono b x,fun i => (a i).1,fun i => (a i).2⟩
  let c : (Fin d → Option Pair) → ℂ := fun x => ∏ i, co P (b i) (x i)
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
  rw [h1]
  refine jint_sum fun x => jint_scale _ ?_
  have hj := Energy.chain P n d (cfg x) (by omega) hε ha hb
  rw [hs] at hj
  exact hj

theorem jint_raw (S : Shape n d) (p' p : Vec) (μ i j : Index) :
    jointEnergyFirstIntegrable (n+1) (raw P S p' p μ i j) := by
  have he : raw P S p' p μ i j =
      fun ℓ => ∑ u, ∑ v, ∑ a, coef P u v a *
        (outerPart P p' p (ℓ 0) μ i j u v (a ∘ S.ct) * bubbles P (a ∘ S.bubble) ℓ) := by
    funext ℓ
    unfold raw
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun a _ => ?_
    rw [strand_eq,coef,outerPart]
    ring
  rw [he]
  exact jint_sum fun u => jint_sum fun v => jint_sum fun a => jint_scale _
    (jint_components P hε ha hb p' p μ i j u v (a ∘ S.bubble) (a ∘ S.ct) S.size)

theorem Valid.joint (h : Valid X S) (hl : loopCount C = n+1)
    (p' p : Vec) (μ i j : Index) : jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ P C (fun _ => p) (fun _ => p'-p)
          (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) ℓ)
          (fun _ => i) (fun _ => j) (fun _ => μ) := by
  rw [hl]
  have hi : jointEnergyFirstIntegrable (n+1) (fun r => raw P S p' p μ i j (transform p r)) :=
    jointEnergyFirstIntegrable_comp_matrix_add _ _ (shiftMatrix n) (by rw [det_shift];simp) _
      (jint_raw P hε ha hb S p' p μ i j)
  have hx := jint_scale (((-1:ℂ)^n)⁻¹) hi
  simp only [← h.integrand,inv_mul_cancel_left₀ (show (-1:ℂ)^n ≠ 0 by simp)] at hx
  simp only [h.forced]
  exact hx

/-- Every contraction in the original family at order nine, with arbitrary
conserved external momenta. -/
theorem jointEnergyFirstIntegrable_vertexChain_three (C : Contraction 1 1 κ)
    (hC : VPChain.IsVPChain 3 C)
    {pOut pIn kIn : Fin 1 → Vec} (hmom : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Index) :
    jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ P C pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  obtain ⟨R,hR,permV,hκ,rfl⟩ := Words.complete Eight.table hC
  refine IntegrableOrderFive.jointEnergyFirstIntegrable_relabelK P permV hκ R.onePI
    (by simp only [Fin.sum_univ_one,hmom]) _ _ _ ?_
  have hn : N ≤ 9 := calc
    _ = ∑ _ : Fin N, 1 := by simp
    _ ≤ ∑ t, (R.kinds t).order := by
      refine Finset.sum_le_sum fun t _ => ?_
      cases R.kinds t <;> decide
    _ = _ := R.order
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hR
  let r : Row Eight.table := ⟨⟨N,by omega⟩,i⟩
  obtain ⟨n,d,S,X,he,_,h⟩ := checked r
  have hl : loopCount (repAt Eight.table r).rep = n+1 :=
    (repAt Eight.table r).loops.trans (by omega)
  have eta {α : Type} (f : Fin 1 → α) : (fun _ : Fin 1 => f 0) = f :=
    funext fun i => congrArg _ (Subsingleton.elim _ _)
  have hk : (fun _ : Fin 1 => pOut 0 - pIn 0) = kIn := by
    rw [hmom,add_sub_cancel_left,eta]
  have hh := h.joint P hε ha hb hl (pOut 0) (pIn 0) (μ 0) (αOut 0) (βIn 0)
  rw [hk,eta pIn,eta pOut,eta αOut,eta βIn,eta μ] at hh
  exact hh

end Path

end
end QED.ChainPilot.Spectral
end
