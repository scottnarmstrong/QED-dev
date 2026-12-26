/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary data used in the three lower-order evaluations
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


def off : Ct := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩

def ordinary (e : ℝ) (D : Ct) := patch e D 0

/-- The quadratic term takes care of two charge insertions on a one-loop diagram.
The multiplicity m is two for the two-point functions and three for the vertex. -/
def shifted (m : ℕ) (e : ℝ) (D : Ct) : Ct :=
  {patch e D 1 with d₁ := fun f _ =>
    e^2 * (D.d₁ f 1 + ((m-1:ℕ):ℝ)/2 * D.d₁ f 0 ^ 2)}

variable (m : ℕ) (e : ℝ) (D : Ct)

theorem off_common : Common (cleared off 1) 3 := by
  intro f j _
  simp [off,cleared,replaceAt,Counterterms.withLevel]

theorem ordinary_common : Common (cleared (ordinary e D) 1) 3 := by
  intro f j _
  simp [ordinary,patch,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel]

theorem shifted_common (h : Common D 3) : Common (cleared (shifted m e D) 1) 3 := by
  intro f j _
  simp [shifted,cleared,replaceAt,Counterterms.withLevel,h f 1 (by decide),h f 0 (by decide)]

theorem off_patch : patch e (cleared off 1) 0 = off := by
  simp [patch,off,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel]

theorem ordinary_patch : patch e (cleared (ordinary e D) 1) 0 = patch e D 0 := by
  simp [ordinary,patch,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel]

theorem shifted_patch : patch e (cleared (shifted m e D) 1) 0 = patch e D 1 := by
  simp [shifted,patch,Charge.Change.patch,cleared,replaceAt,Counterterms.withLevel]

theorem ordinary_zero (f : Fields) :
    scalar e (cleared (ordinary e D) 1) f [0] = 0 := by
  simp [scalar,VertexReduction.delta,ordinary,patch,Charge.Change.patch,cleared,replaceAt,
    Counterterms.withLevel]

theorem off_zero (f : Fields) : scalar e (cleared off 1) f [0] = 0 := by
  simp [scalar,VertexReduction.delta,off,cleared,replaceAt,Counterterms.withLevel]

theorem shifted_one (f : Fields) :
    scalar e (cleared (shifted m e D) 1) f [0] = scalar e D f [1] +
      ((m-1:ℕ):ℂ)/2 * scalar e D f [0,0] := by
  simp [scalar,VertexReduction.delta,shifted,cleared,replaceAt,Counterterms.withLevel]
  ring

theorem off_amount (P : Params) (Φ : Lepton.Flavors Fields) (X : External nf na)
    {z : Skeleton nf na} (h : ¬ pure z) : amount P Φ off X z = 0 := by
  unfold pure at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  let t : CtVertex z.kinds := ⟨i,hi⟩
  have he : cleared off 0 = off := by simp [off,cleared,replaceAt,Counterterms.withLevel]
  have hz := at_cleared P Φ off z.rep 0 t X.pOut X.pIn X.kIn X.α X.β X.μ
  rw [Pi.zero_apply,he] at hz
  rw [amount,hz,mul_zero]

end
end QED.OrderNine.Campaign.Source.Reduction
end
