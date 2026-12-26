/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Shares.Readings

/-!
# Existence and uniqueness of the two shares

At fixed admissible regulators and counterterms renormalized through order `e⁴`, exactly one triple
satisfies `IsTwoLoopVPShareOnShell`, and exactly one satisfies `IsVPChainTwoShareOnShell`.
-/

@[expose] public section
open QED.WickModel (Params Contraction IsOnePI)
open QED.Numerical.Level (cleared)
open QED.OrderNine (Ct Regulated lower flavors)
namespace QED.FourLoop.Shares

variable {P : Params} {D : Ct}

/-- The graphs of a class together with the one-vertex graphs. -/
abbrev withTree {nf na : ℕ}
    (G : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Prop) :
    Selection nf na :=
  fun {N _} C _ => IsOnePI C ∧ (G C ∨ N = 1)

theorem withTree_proper {nf na : ℕ}
    (G : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Prop) :
    Proper (withTree G) :=
  ⟨fun _ _ h => h.1,fun _ _ h hn => ⟨h,.inr hn⟩⟩

/-- The selections of `IsTwoLoopVPShareOnShell`. -/
abbrev selfA : Selection 1 0 := withTree IsTwoLoopVPSelfEnergy
abbrev vertexA : Selection 1 1 := withTree ThreeLoop.IsSetA

/-- The selections of `IsVPChainTwoShareOnShell`. -/
abbrev selfC : Selection 1 0 := withTree (IsVPChainSelfEnergy 2)
abbrev vertexC : Selection 1 1 := withTree (VPChain.IsVPChain 2)

theorem twoLoop_iff (s : ℝ × ℝ × ℝ) :
    IsTwoLoopVPShareOnShell P (flavors P) D s ↔ Share P (flavors P) D selfA vertexA s := Iff.rfl

theorem chain_iff (s : ℝ × ℝ × ℝ) :
    IsVPChainTwoShareOnShell P (flavors P) D s ↔ Share P (flavors P) D selfC vertexC s := Iff.rfl

/-- **The share of the fourth-order vacuum polarization exists and is unique.** -/
theorem existsUnique_isTwoLoopVPShareOnShell (hp : Regulated P) (hd : lower P D) :
    ∃! s : ℝ × ℝ × ℝ, IsTwoLoopVPShareOnShell P (flavors P) D s :=
  share_exists_unique hp hd (withTree_proper _) (withTree_proper _)

/-- **The share of the chain of two second-order vacuum polarizations exists and is unique.** -/
theorem existsUnique_isVPChainTwoShareOnShell (hp : Regulated P) (hd : lower P D) :
    ∃! s : ℝ × ℝ × ℝ, IsVPChainTwoShareOnShell P (flavors P) D s :=
  share_exists_unique hp hd (withTree_proper _) (withTree_proper _)

end QED.FourLoop.Shares
end
