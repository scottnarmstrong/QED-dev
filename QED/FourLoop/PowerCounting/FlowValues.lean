/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowDistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same subtractions on real and complex momenta
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded
open scoped Classical
variable {F : Type} (Φ : Lepton.Flavors F)

open QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB

variable {ι : Type}

def particle (a : Labels ι F) : Masses ι := fun i => (a i).map Φ.mass

theorem paid_map {a : Labels (FermionLine C) F} {e : FermionLine C → ℕ} (h : paid e a) :
    paid e (particle Φ a) := by
  simpa only [paid,Gain,particle,List.length_map] using h

abbrev CVec := Fin 4 → ℂ

def kernels (ε : ℝ) (k : ι → CVec) : Kernels ι F :=
  fun i x => (denC (Φ.mass x) ε (k i))⁻¹

theorem resolvent {ε : ℝ} {k : ι → CVec}
    (h : ∀ i x, denC (Φ.mass x) ε (k i) ≠ 0) :
    Resolvent Φ.mass (kernels Φ ε k) := by
  intro i x y
  apply inverse_pair (h i x) (h i y)
  unfold denC
  ring

theorem at_real {ε : ℝ} (hε : 0 < ε) (k : ι → Vec) :
    Resolvent Φ.mass (kernels Φ ε (fun i => cv (k i))) := by
  refine resolvent Φ fun i x => ?_
  rw [denC_cv]
  exact propDenom_ne_zero hε.ne' _

variable [Fintype ι]

theorem listed_complex (a : Labels ι F) (ε : ℝ) (k : ι → CVec) :
    listed a (kernels Φ ε k) = ∏ i, dProdC ε (particle Φ a i) (k i) := by
  simp only [listed,dProdC,particle,List.map_map,Function.comp_def]
  rfl

theorem listed_real (a : Labels ι F) (ε : ℝ) (k : ι → Vec) :
    listed a (kernels Φ ε (fun i => cv (k i))) = denoms ε (particle Φ a) k := by
  simp only [listed_complex,dProdC_cv,denoms]

variable [Fintype F]

theorem weighted_real (ε : ℝ) (e : FermionLine C → ℕ) (k : FermionLine C → Vec) :
    weighted Φ ε e k = pool Φ e (kernels Φ ε (fun i => cv (k i))) := by
  simp only [weighted,pool,labelFactor,massFactor,kernels,denC_cv,dProd,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rfl

theorem value_real {e : FermionLine C → ℕ} (W : Expansion Φ.mass (paid e) (pool Φ e))
    {ε : ℝ} (hε : 0 < ε) (k : FermionLine C → Vec) :
    weighted Φ ε e k = ∑ j, W.weight j * denoms ε (particle Φ (W.den j)) k := by
  rw [weighted_real,W.value _ (at_real Φ hε k)]
  simp only [listed_real]

end
end QED.PowerCounting
end
