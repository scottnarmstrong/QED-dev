/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorPlacement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The prescription limit of the difference equals the five T1 limits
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

def localV (P : Params) (D : Ct) (p' p : Momentum) :=
  ∑ k, ctLimitV (sCls k) (scaled P D) p p'

theorem five_limit (hp : Regulated P) (D : Ct) (hs : IsPairQ P.m p' p) (μ i j : Fin 4) :
    Tendsto (fun ε => five {P with ε} D p' p μ i j) (𝓝[>] 0) (𝓝 (localV P D p' p μ i j)) := by
  simp only [five_eq,localV,Finset.sum_apply,Matrix.sum_apply]
  exact tendsto_finsetSum _ fun k _ => tendsto_ctLimitV (sCls k) (scaled P D) hp.hm hp.hγ hp.hΛ
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.le μ i j

def onShell (P : Params) (D : Ct) (q : ℝ) :=
  CovFamily.canonicalLimit (EntryLim (openLine P (flavors P) D)) P.m q

theorem actual (hp : Regulated P) (D : Ct) (hq : 0 < q) :
    Approaches (openSector P D (boostMomentum P.m q) (restMomentum P.m)) (onShell P D q) :=
  (Routing.regular P (flavors P) D hp.hm hp.hγ hp.hΛ).cov.lim_canonicalLimit hq

theorem subtract (hp : Regulated P) (ho : Only D E) (hq : 0 < q) :
    onShell P D q - onShell P E q =
      (1/I) • (localV P D (boostMomentum P.m q) (restMomentum P.m) -
        localV P E (boostMomentum P.m q) (restMomentum P.m)) := by
  have hs := HCValue.isPairQ_canonical' hp.hm hq
  funext μ
  ext i j
  have hl := (actual hp D hq μ i j).sub (actual hp E hq μ i j)
  have hr := ((five_limit hp D hs μ i j).sub (five_limit hp E hs μ i j)).const_mul (1/I)
  exact tendsto_nhds_unique (hl.congr fun ε => difference ho P _ _ μ i j ε) hr
end
end QED.OrderNine.Campaign.Donor
end
