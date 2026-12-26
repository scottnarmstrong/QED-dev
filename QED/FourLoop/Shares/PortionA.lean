/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Insert
public import QED.FourLoop.Shares.Existence

/-!
# The portion of group II(a) is the on-shell share
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.Shares
open QED.ChainPilot QED.ChainPilot.Marked.Coil
open QED.Numerical.Level (cleared)
open QED.ChainPilot.KS (Physical)
open Panel.Ports (Balance.derivative Single.units Single.line)
open QED.ChainProof.SetCRegDisp MeasureTheory QED.PowerCounting
open QED.Dirac
noncomputable section

variable {P : Params} {D : Ct}

/-- A counterterm slice as a triple `(d₁, d₂, d_m)`. -/
def triple (s : QED.OrderNine.Campaign.Donor.Slice) : ℝ × ℝ × ℝ := (s.charge,s.kinetic,s.mass)

/-- The share read off from a normalized photon function `R`. -/
def shareOf (P : Params) (R : ℝ → ℝ) : ℝ × ℝ × ℝ :=
  let x := Balance.derivative P R
  let y := seShellVal R P.m
  let r := 128*Real.pi^6
  (x/r,x/r,(x-y)/r)

/-- **The affine system of a dressed one-loop family is solved by the shell functionals.** -/
theorem share_of (hp : Regulated P) (hd : lower P D) {S : Selection 1 0} {V : Selection 1 1}
    (hs : Proper S) (hv : Proper V) {M : CVec → Mixed.Duo → ℂ} {q : ℂ → ℂ}
    {R : ℝ → ℝ} (hq : Tame q) (hM : Dressed M q)
    (hR : ∀ K : ℝ, 0 < K → (K:ℂ)*q K = (((Single.units P)⁻¹*R K:ℝ):ℂ))
    (hS : SelfForm P (cleared D 2) S M) (hV : VertexForm P (cleared D 2) V M) :
    Share P (flavors P) D S V (shareOf P R) := by
  have hd' := clear_lower hd
  have hi := tame_int hq (inv_ne_zero (units_ne hp)) hR
  obtain ⟨h1,h2⟩ := self_readings hp hd' hq hM hR hi hs.irreducible hS
  have h3 := vertex_reading hp hd' hq hM hR hi hv.irreducible hV
  rw [radial_shell hp.hm hi] at h1
  rw [radialD_shell hp.hm hi] at h2 h3
  have he := hp.he
  have hm := hp.hm.ne'
  have hπ := Real.pi_ne_zero
  rw [share_equations hp hd hs hv,h1,h2,h3]
  simp only [shareOf,Balance.derivative,Single.units]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> field_simp <;> ring

/-- **The portion of group II(a) is the on-shell share of the fourth-order polarization.** -/
theorem portion_isTwoLoopVPShareOnShell (hp : Physical P) (hd : lower P D) :
    IsTwoLoopVPShareOnShell P (flavors P) D (triple (Panel.Ports.Single.portion P)) := by
  obtain ⟨f,hf⟩ := Panel.Ports.Single.exists_valid hp
  have he : triple (Panel.Ports.Single.portion P) = shareOf P (Single.line P) := rfl
  rw [he]
  have hp' := hp.toRegulated
  have hr := share_of hp' hd (S:=selfA) (V:=vertexA) (withTree_proper _) (withTree_proper _)
    (tameA hp' hf) (dressedA hp (clear_lower hd) hf) (realA hp hf) (selfA_form hp' hd)
    (vertexA_form hp' hd)
  exact (twoLoop_iff _).mpr hr

end
end QED.FourLoop.Shares
end
