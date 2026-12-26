/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Open-value response to an arbitrary substitution at grade two
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZeroExplicit
open QED.TwoLoop.LimitCovariance QED.OneLoop QED.ChainProof.SetEFixed
open QED.ChainProof.SetCRegDisp
variable {q : ℝ}

def transfer (P : Params) (D : Ct) (q : ℝ) :=
  formFactorProj₂ P.e P.m (boostMomentum P.m q) (restMomentum P.m)
    (localV P D (boostMomentum P.m q) (restMomentum P.m))

def pauli (P : Params) (D : Ct) :=
  ∑ k, ctZero (sCls k) (scaled P D) / (64*(P.e:ℂ)*(P.m:ℂ)^5)

theorem zero (hp : Regulated P) (D : Ct) :
    Tendsto (transfer P D) (𝓝[>] 0) (𝓝 (pauli P D)) := by
  unfold transfer
  simp only [localV,HCValue.formFactorProj₂_sum]
  exact tendsto_finsetSum _ fun k _ => tendsto_formFactorProj₂_ctLimitV (sCls k) (scaled P D)
    hp.hm hp.hγ hp.hΛ P.e

theorem linear (P : Params) (p' p : Momentum) (U V : OrderNine.Vertex) :
    formFactorProj₂ P.e P.m p' p (U - V) =
      formFactorProj₂ P.e P.m p' p U - formFactorProj₂ P.e P.m p' p V := by
  simp only [formFactorProj₂_eq_pauliNum,pauliNum_eq_sum,Pi.sub_apply,Matrix.sub_apply,
    mul_sub,Finset.sum_sub_distrib,sub_div]

theorem coupled (hp : Regulated P) (ho : Only D E) (hq : 0 < q) :
    mapped P (flavors P) D q - mapped P (flavors P) E q =
      QED.PowerCounting.Joint.normalization P * ((1/I) * (transfer P D q - transfer P E q)) := by
  let F := formFactorProj₂ P.e P.m (boostMomentum P.m q) (restMomentum P.m)
  let c := 256 * (Real.pi:ℂ)^8
  change c * F (onShell P D q) / (P.e:ℂ)^8 - c * F (onShell P E q) / (P.e:ℂ)^8 = _
  unfold F
  rw [←sub_div,←mul_sub,←linear,subtract hp ho hq,formFactorProj₂_const_smul,linear,
    QED.PowerCounting.Joint.normalization]
  unfold transfer c
  ring

theorem response (hp : Regulated P) (ho : Only D E) :
    openValue P D - openValue P E = QED.PowerCounting.Joint.normalization P *
      ((1/I) * (pauli P D - pauli P E)) := by
  have hl (V : Ct) := mapped_limit P (flavors P) V hp.hm hp.he hp.hγ hp.hΛ
  have hr := (((zero hp D).sub (zero hp E)).const_mul (1/I)).const_mul
    (QED.PowerCounting.Joint.normalization P)
  refine tendsto_nhds_unique (((hl D).sub (hl E)).congr' ?_) hr
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  exact coupled hp ho hq
end
end QED.OrderNine.Campaign.Donor
end
