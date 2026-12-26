/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowEnough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite linear combinations of lists of propagator masses
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

variable {ι : Type} [Fintype ι]
abbrev Vec := Fin 4 → ℝ
abbrev Masses (ι : Type) := ι → List ℝ

def denoms (ε : ℝ) (a : Masses ι) (k : ι → Vec) :=
  ∏ i, dProd ε (a i) (k i)

variable {F : Type}
abbrev Labels (ι F : Type) := ι → List F
abbrev Kernels (ι F : Type) := ι → F → ℂ

def listed (a : Labels ι F) (r : Kernels ι F) :=
  ∏ i, ((a i).map (r i)).prod

/-- The algebra used before integration. This also holds on the deformed contour. -/
def Resolvent (μ : F → ℝ) (r : Kernels ι F) :=
  ∀ i x y, r i x = r i y - ((μ x:ℂ)^2 - (μ y:ℂ)^2) * (r i x * r i y)

/-- The lists contain only original mass labels. A single expansion is valid for
every prescription, including zero on a contour with no poles. -/
structure Expansion (μ : F → ℝ) (P : Labels ι F → Prop) (v : Kernels ι F → ℂ) where
  ι' : Type
  [finite : Fintype ι']
  den : ι' → Labels ι F
  weight : ι' → ℂ
  pass : ∀ j, P (den j)
  value : ∀ r, Resolvent μ r → v r = ∑ j, weight j * listed (den j) r

attribute [instance] Expansion.finite

namespace Expansion
variable {μ : F → ℝ} {P Q : Labels ι F → Prop} {u v : Kernels ι F → ℂ}

def mono (w : Expansion μ P v) (h : ∀ a, P a → Q a) : Expansion μ Q v :=
  ⟨w.ι',w.den,w.weight,fun j => h _ (w.pass j),w.value⟩

def eq (w : Expansion μ P v) (h : ∀ r, Resolvent μ r → u r = v r) : Expansion μ P u :=
  ⟨w.ι',w.den,w.weight,w.pass,fun r hr => (h r hr).trans (w.value r hr)⟩

def add (w : Expansion μ P v) (y : Expansion μ P u) :
    Expansion μ P (fun r => v r + u r) where
  ι' := w.ι' ⊕ y.ι'
  den := Sum.elim w.den y.den
  weight := Sum.elim w.weight y.weight
  pass := by rintro (i|j); exact w.pass i; exact y.pass j
  value := by intro r hr; rw [w.value _ hr,y.value _ hr,Fintype.sum_sum_type];rfl

def zero (h : ∀ r, v r = 0) : Expansion μ P v where
  ι' := Empty
  den := Empty.elim
  weight := Empty.elim
  pass i := Empty.elim i
  value := by simp [h]

end Expansion

def Orders (r : ℕ) (a : Labels ι F) :=
  (∀ i, 1 ≤ (a i).length) ∧ r ≤ ∑ i, ((a i).length - 1)

def count (a : Labels ι F) := ∑ i, (a i).length

def poles (b : F) (S : Finset ι) (a : Labels ι F) (m : F) : Labels ι F :=
  open Classical in fun i => (if i ∈ S then m else b) :: a i

theorem orders (b : F) (S : Finset ι) (a : Labels ι F) (m : F) :
    Orders (count a) (poles b S a m) := by simp [poles,Orders,count]

variable [Fintype F]

def combination (b : F) (w : F → ℂ) (S : Finset ι) (a : Labels ι F)
    (k : Kernels ι F) := ∑ f, w f * listed (poles b S a f) k

def basic (b : F) (μ : F → ℝ) (w : F → ℂ) (S : Finset ι) (a : Labels ι F) :
    Expansion μ (Orders (count a)) (combination b w S a) where
  ι' := F
  den f := poles b S a f
  weight := w
  pass f := orders b S a f
  value _ _ := rfl

end
end QED.PowerCounting
end
