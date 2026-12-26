/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two smaller families of line momenta that still separate every loop variable
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {L : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spinRows (C : Contraction nf na κ) (f : FermionLine C) : Row (n C) :=
  if κ f.1.1 = .fermionCt then 0 else coefficients C (.inl f)

def lightRows (C : Contraction nf na κ) (a : Wick.PhotonSlot κ) : Row (n C) :=
  forward (channel (coefficients C) a)

def bothRows (c : Choice C) : Wick.PhotonSlot κ ⊕ ClosedLoop C → Row (n C) :=
  Sum.elim (lightRows C) (fun z => coefficients C (.inl (c z).1))

def Spans {ι : Type} (r : ι → Row L) :=
  ∀ x : Fin L → ℝ, (∀ i, reading (r i) x = 0) → x = 0

theorem spin_span (hc : External C) : Spans (spinRows C) := by
  intro x hx
  refine spin hc x fun f hf => ?_
  simpa only [evaluate,spinRows,ite_eq_right hf] using hx f

theorem read_neg (r : Row L) (x : Fin L → E) : reading (-r) x = -reading r x := by
  simp [reading]

theorem read_zero (x : Fin L → E) : reading 0 x = 0 := by simp [reading]

theorem read_current (x : Fin (n C) → ℝ) (a : Wick.PhotonSlot κ) :
    reading (current (coefficients C) a) x = current (evaluate C x) a := by
  by_cases h : ∃ i : PhotonLine C ⊕ PhotonLine C, side i = a
  · obtain ⟨g|g,rfl⟩ := h
    · change reading (current _ g.head) x = current _ g.head
      rw [head,head];rfl
    · change reading (current _ g.1) x = current _ g.1
      rw [foot,foot,read_neg];rfl
  · push Not at h
    rw [current,current,absent h,absent h,read_zero]

theorem read_balance (hV : VerticesConnected C) (x : Fin (n C) → E) :
    (∏ a, nu (reading (lightRows C a) x))^2 =
      ∏ a, nu (reading (channel (coefficients C) a) x) :=
  oriented (coefficients C) (balances hV) (fun r => nu (reading r x))
    (by simp [read_zero,nu]) (fun _ => nu_pos _) (by intro r; rw [read_neg,nu,nu,norm_neg])

theorem both_span (hc : External C) (c : Choice C) : Spans (bothRows c) := by
  intro x hx
  apply photon_zero hc x _ c (fun z => hx (.inr z))
  intro a ha
  have hh (b : Wick.PhotonSlot κ) : reading (lightRows C b) x = 0 := hx (.inl b)
  let f (b : Wick.PhotonSlot κ) := nu (reading (channel (coefficients C) b) x)
  have h : ∏ b, f b = 1 := (read_balance hc.connected x).symm.trans (by simp [hh,nu])
  have h₁ : 1 ≤ f a := one_le_nu _
  have h₂ : f a ≤ 1 := by
    rw [← h,← Finset.prod_singleton f a]
    apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    · exact fun _ _ => (nu_pos _).le
    · exact fun _ _ _ => one_le_nu _
  have he := le_antisymm h₂ h₁
  rw [show f a = 1+‖current (evaluate C x) a‖ by
        unfold f channel
        rw [ite_eq_right ha,read_current]; rfl] at he
  exact norm_eq_zero.mp (by linarith)

end
end QED.PowerCounting
end
