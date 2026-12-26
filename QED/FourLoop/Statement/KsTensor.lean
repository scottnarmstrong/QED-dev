/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsPhoton
import QED.WickModel.LszPhotonLeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two ordered insertions and the extracted scalar

The graded polarization already includes 1/i. At every spacelike
momentum the sum of the two ordered products has a real transverse
scalar. The pointwise limit here does not interchange the prescription
with the remaining on-shell vertex integral.
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Graded QED.Chain QED.Chain.ChainB
open QED.ChainProof.HCValue QED.ChainProof.SetAKS QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli QED.ChainProof.SetARegLim QED.ChainPilot
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit QED.OrderNine
open QED.WickModel (Params)
namespace QED.ChainPilot.KS
noncomputable section

open QED.GradedProof QED.GradedProof.RPi4 QED.ChainProof
open QED.TwoLoop.VPHalfAtAssembly QED.TwoLoop.Insertion
open QED.ChainPilot.Spectral (prop Tensor join sandwich pair_merge)

open QED.TwoLoop.VPUnitNested

def combine (d U V : Tensor) : Tensor := sandwich d (join d U V)

def insertion (X : Params) (D : Ct) (ε : ℝ) (k : Momentum) : Tensor :=
  let d := prop X ε k
  let U := vp X D 1 ε k
  let V := vp X D 2 ε k
  combine d U V + combine d V U

def projector (k : Momentum) (u v : Fin 4) : ℂ :=
  gPhoton u v - Spectral.lower k u v / (Minkowski.dot k k : ℂ)

def IsKernel (X : Params) (D : Ct) (H : ℝ → ℝ) : Prop :=
  (∀ t, t ≤ 0 → H t = 0) ∧ ∀ k : Momentum, 0 < Minkowski.dot k k → ∀ u v,
    Tendsto (fun ε => insertion X D ε k u v) (𝓝[>] 0)
      (𝓝 ((H (Minkowski.dot k k) : ℂ) * projector k u v))

def Converges (f : ℝ → Tensor) (T : Tensor) : Prop :=
  ∀ u v, Tendsto (fun ε => f ε u v) (𝓝[>] 0) (𝓝 (T u v))

theorem Converges.combine_lim {f g h : ℝ → Tensor} {B U V : Tensor}
    (hf : Converges f B) (hg : Converges g U) (hh : Converges h V) :
    Converges (fun ε => combine (f ε) (g ε) (h ε)) (combine B U V) := by
  intro u v
  have hin : Converges (fun ε => join (f ε) (g ε) (h ε)) (join B U V) := by
    intro x y
    exact tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
      ((hg x a).mul (hf a b)).mul (hh b y)
  exact tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
    ((hf u a).mul (hin a b)).mul (hf v b)

variable {X : Params} {D : Ct} {k : Momentum}

theorem prop_lim (X : Params) (hk : 0 < Minkowski.dot k k) :
    Converges (fun ε => prop X ε k) (prop X 0 k) :=
  fun u v => WickModel.tendsto_photonPropagator_zero (by nlinarith) (by nlinarith) u v

theorem combine_eq (X : Params) (hk : 0 < Minkowski.dot k k) (a b : ℂ) (u v : Fin 4) :
    combine (prop X 0 k) (vpT a 0 k) (vpT b 0 k) u v =
      a * b * (Minkowski.dot k k : ℂ)^2 * (photonD X.mγ X.Λ (Minkowski.dot k k):ℂ)^3 *
        projector k u v := by
  let d := prop X 0 k
  let c := photonScalar X.mγ X.Λ 0 k
  let A := Spectral.mergeA (Minkowski.dot k k) a 0 b 0
  have hA : A = a*b*(Minkowski.dot k k:ℂ) := by simp [A,Spectral.mergeA]
  have hc : c = (photonD X.mγ X.Λ (Minkowski.dot k k):ℂ) := by
    simp [c,photonScalar,photonD,one_div]
  have ht := sandwich_vpT X.mγ X.Λ 0 A (0*0) k u v
  simp only [photonPropagator_neg'] at ht
  have h0 : (Minkowski.dot k k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  calc
    _ = c * (∑ i, ∑ j, d u i * vpT A (0*0) k i j * d v j) := by
      simp only [combine,sandwich,d,pair_merge,Finset.mul_sum,A,c]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      unfold d prop
      rw [ht,hA,← hc]
      unfold projector Spectral.lower c
      field_simp
      ring

theorem Physical.isKernel (h : Physical X) (hd : lower X D) : IsKernel X D (R X X) := by
  refine ⟨fun t ht => by simp [R,setAR,not_lt.mpr ht],?_⟩
  intro k hk u v
  have h1 : Converges (fun ε => vp X D 1 ε k) (vpT (onePol X (Minkowski.dot k k)) 0 k) :=
    h.vp1 hd hk
  have h2 : Converges (fun ε => vp X D 2 ε k) (vpT (twoPol X (Minkowski.dot k k)) 0 k) :=
    h.vp2 hd hk
  have hp := prop_lim X hk
  have hi := (hp.combine_lim h1 h2 u v).add (hp.combine_lim h2 h1 u v)
  rw [combine_eq X hk,combine_eq X hk] at hi
  convert hi using 2
  · rfl
  simp only [onePol,twoPol,R,dressed,setAR,hk,↓reduceIte]
  push_cast
  ring

theorem IsKernel.unique {H G : ℝ → ℝ} (h : IsKernel X D H) (g : IsKernel X D G) : H = G := by
  funext t
  by_cases ht : 0 < t
  · have hk : 0 < Minkowski.dot (spVec t) (spVec t) := (dot_spVec ht.le).symm ▸ ht
    have he := tendsto_nhds_unique (h.2 _ hk 2 2) (g.2 _ hk 2 2)
    rw [dot_spVec ht.le] at he
    have hu : projector (spVec t) 2 2 = 1 := by
      simp [projector,gPhoton,Minkowski.metric,Spectral.lower,Minkowski.lower,spVec]
    simpa [hu] using he
  · exact (h.1 _ (le_of_not_gt ht)).trans (g.1 _ (le_of_not_gt ht)).symm

end
end QED.ChainPilot.KS
end
