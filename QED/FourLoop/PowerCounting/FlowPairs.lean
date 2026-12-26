/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oppositely directed homogeneous photon transfers have identical products
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {X : Type} [AddCommGroup X] (k : Line C → X)

theorem ports {M : Type} [CommMonoid M]
    (g : Wick.PhotonSlot κ → X → M) (h : ∀ a, g a 0 = 1) :
    ∏ a, g a (current k a) =
      ∏ l : PhotonLine C, g l.head (k (.inr l)) * g l.1 (-k (.inr l)) := by
  unfold current
  rw [place_prod side_inj _ g h,Fintype.prod_sum_type,Finset.prod_mul_distrib]
  rfl

def channel (k : Line C → X) (a : Wick.PhotonSlot κ) :=
  if κ a.1 = .photonCt then 0 else current k a

def localPair (k : Line C → X) (a : Wick.PhotonSlot κ) :=
  if κ a.1 = .photonCt then current k a else 0

theorem split_ends (g : X → ℝ) (hg : g 0 = 1) :
    (∏ a, g (channel k a)) * (∏ a, g (localPair k a)) = ∏ a, g (current k a) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by
    unfold channel localPair
    split <;> simp [hg]

theorem reflect_local (h : Balanced k) (g : X → ℝ) :
    ∏ a, g (localPair k a) = ∏ a, g (-localPair k a) := by
  rw [Fintype.prod_sigma,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases he : κ t = .photonCt
  · rw [pair_product he (fun a => g (localPair k a)),pair_product he (fun a => g (-localPair k a))]
    have h₁ : localPair k (first t he) = current k (first t he) := ite_eq_left he
    have h₂ : localPair k (second t he) = current k (second t he) := ite_eq_left he
    simp only [h₁,h₂,opposite h he,neg_neg]
    rw [mul_comm]
  · simp [localPair,he]

theorem reflect_channels (h : Balanced k) (g : X → ℝ) (hg : g 0 = 1) (hp : ∀ u, 0 < g u) :
    ∏ a, g (channel k a) = ∏ a, g (-channel k a) := by
  apply mul_right_cancel₀ (show (∏ a, g (localPair k a)) ≠ 0 from
    (Finset.prod_pos (fun _ _ => hp _)).ne')
  rw [split_ends k g hg,reflect_local k h g,split_ends k (fun x => g (-x)) (by simp [hg]),
    ports k (fun _ x => g x) (fun _ => hg),ports k (fun _ x => g (-x)) (by simp [hg])]
  exact Finset.prod_congr rfl fun _ _ => by simp only [neg_neg]; rw [mul_comm]

open scoped Classical
variable {L : ℕ}

/-- Retain one orientation. Zero contributes the multiplicative identity. -/
def forward (r : Row L) := if toLex r < toLex (-r) then r else 0

theorem half (g : Row L → ℝ) (hg : g 0 = 1) (hn : ∀ r, g (-r) = g r) (r : Row L) :
    g (forward r) * g (forward (-r)) = g r := by
  simp only [forward,neg_neg]
  split_ifs with h he he
  · exact (h.not_gt he).elim
  · rw [hg,mul_one]
  · rw [hg,one_mul,hn]
  have eq := toLex_inj.mp (le_antisymm (le_of_not_gt he) (le_of_not_gt h))
  have hr : r = 0 := funext fun i => by
    have hv := congrFun eq i
    simp only [Pi.neg_apply] at hv
    change r i = 0
    omega
  simp [hr,hg]

theorem oriented (r : Line C → Row L) (h : Balanced r)
    (g : Row L → ℝ) (hg : g 0 = 1) (hp : ∀ u, 0 < g u) (hn : ∀ u, g (-u) = g u) :
    (∏ a, g (forward (channel r a)))^2 = ∏ a, g (channel r a) := by
  have he := reflect_channels r h (fun u => g (forward u))
    (by simp [forward,hg]) (fun _ => hp _)
  simpa only [Finset.prod_mul_distrib,← he,← sq] using
    Finset.prod_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
      (fun a _ => half g hg hn (channel r a))

end
end QED.PowerCounting
end
