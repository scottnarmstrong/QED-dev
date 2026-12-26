/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integer rows satisfy all the conservation laws and separate the loop variables
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

open QED.TwoLoop.Relabel
abbrev n (C : Contraction nf na κ) := loopCount C
abbrev Row (L : ℕ) := Fin L → ℤ

def coefficients (C : Contraction nf na κ) (f : Line C) : Row (n C) :=
  fun j => loopCoeff C f j.val

theorem momentum_eq (p' p : Fin nf → Fin 4 → ℝ) (q : Fin na → Fin 4 → ℝ)
    (ℓ : Loops (n C)) (f : Line C) :
    lineMomentum₂ C p' p q ℓ f =
      momentum (coefficients C f) (extPart C p' p q f) ℓ :=
  lineMomentum₂_eq_loopCoeff p' p q ℓ f

theorem vanish (C : Contraction nf na κ) (v : Fin N) :
    externalMomentum C 0 0 0 v = 0 := by simp [externalMomentum]

def evaluate (C : Contraction nf na κ) (x : Fin (n C) → ℝ) (f : Line C) :=
  reading (coefficients C f) x

theorem diagonal (x : Fin (n C) → ℝ) (f : Line C) :
    lineMomentum₂ C 0 0 0 (fun i _ => x i) f = fun _ => evaluate C x f := by
  have hh : extPart C 0 0 0 f = 0 := by simp [extPart,vanish]
  rw [momentum_eq,hh]
  funext i
  simp [momentum,evaluate,reading,Finset.sum_apply]

theorem separate (C : Contraction nf na κ) :
    Function.Injective (evaluate C) := by
  intro x y h
  let dx : Loops (n C) := fun i _ => x i
  let dy : Loops (n C) := fun i _ => y i
  have hu : lineMomentum₂ C 0 0 0 dx = lineMomentum₂ C 0 0 0 dy := by
    funext f
    unfold dx dy
    rw [diagonal,diagonal,h]
  have hh := congrArg (chordValues (C:=C) (L:=n C) rfl) hu
  rw [chordValues_lineMomentum₂,chordValues_lineMomentum₂] at hh
  exact funext fun i => congrFun (congrFun hh i) 0

theorem routing (hV : VerticesConnected C) (x : Fin (n C) → ℝ) (v : Fin N) :
    ∑ f : Line C, ((if f.ends.2 = v then evaluate C x f else 0)
      - (if f.ends.1 = v then evaluate C x f else 0)) = 0 := by
  have hu := isConserved_lineMomentum₂ (pOut:=0) (pIn:=0) (kIn:=0)
    hV (by simp [vanish]) (fun i _ => x i) v
  simpa only [inflow,vanish,add_zero,diagonal,Finset.sum_apply,Pi.sub_apply,ite_apply,
    Pi.zero_apply] using congrFun hu 0

theorem load (hV : VerticesConnected C) (x : Fin (n C) → ℝ) :
    Balanced (evaluate C x) := balanced _ (routing hV x)

theorem balances (hV : VerticesConnected C) : Balanced (coefficients C) := by
  apply balanced
  intro v
  funext j
  have he : ∀ f : Line C, evaluate C (Pi.single j 1) f = ((coefficients C f j : ℤ) : ℝ) := by
    intro f
    rw [evaluate,reading_real]
    simp [Pi.single_apply,mul_ite]
  have hu := routing hV (Pi.single j 1) v
  simp only [he] at hu
  simp only [Finset.sum_apply,Pi.sub_apply,ite_apply,Pi.zero_apply]
  exact_mod_cast hu

end
end QED.PowerCounting
end
