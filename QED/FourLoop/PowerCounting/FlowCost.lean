/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon exponent accounting at each end of each line
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open scoped Classical

def atSpin (f : FermionLine C) := if κ f.1.1 = .fermionCt then 0 else 1
def atSlot (a : Wick.PhotonSlot κ) := if κ a.1 = .photonCt then 0 else 2
def atLight (g : PhotonLine C) := atSlot g.head + atSlot g.1

/-- Each endpoint at a gauge vertex reserves two powers of photon decay.
Each closed spin cycle needs four additional powers, in any distribution. -/
structure Enough {C : Contraction nf na κ} (e : Line C → ℕ) : Prop where
  photon : ∀ g, atLight g ≤ e (.inr g)
  spin : ∀ f, atSpin f ≤ e (.inl f)
  pv : ∀ z : ClosedLoop C, 4 ≤ ∑ i : Circuit z, (e (.inl i.1) - atSpin i.1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def size (x : Fin (n C) → E) (l : Line C) := nu (reading (coefficients C l) x)
theorem large (x : Fin (n C) → E) (l : Line C) : 1 ≤ size x l := one_le_nu _

theorem photons (hV : VerticesConnected C) (x : Fin (n C) → E) :
    product (lightRows C) x ^ 4 = ∏ g : PhotonLine C, size x (.inr g) ^ atLight g := by
  have h := ports (coefficients C) (fun a r => nu (reading r x) ^ atSlot a)
    (by intro a; simp [nu,read_zero])
  have he (a : Wick.PhotonSlot κ) :
      nu (reading (channel (coefficients C) a) x) ^ 2 =
        nu (reading (current (coefficients C) a) x) ^ atSlot a := by
    unfold atSlot channel
    split
    · simp [nu,read_zero]
    · rfl
  rw [product,show (4:ℕ) = 2*2 by rfl,pow_mul,read_balance hV,← Finset.prod_pow]
  simp only [he]
  refine h.trans (Finset.prod_congr rfl fun g _ => ?_)
  simp only [size,atLight,read_neg,nu,norm_neg,pow_add]

theorem fixed_spin (C : Contraction nf na κ) (x : Fin (n C) → E) :
    product (spinRows C) x = ∏ f : FermionLine C, size x (.inl f) ^ atSpin f := by
  unfold product
  refine Finset.prod_congr rfl fun f _ => ?_
  unfold atSpin spinRows
  split
  · simp [nu,read_zero]
  · rw [pow_one];rfl

theorem photon_bound (hV : VerticesConnected C) (x : Fin (n C) → E)
    {e : Line C → ℕ} (he : Enough e) :
    product (lightRows C) x ^ 4 ≤ ∏ g : PhotonLine C, size x (.inr g) ^ e (.inr g) := by
  rw [photons hV]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (nu_pos _).le _)
    fun g _ => pow_le_pow_right₀ (large x _) (he.photon g)

end
end QED.PowerCounting
end
