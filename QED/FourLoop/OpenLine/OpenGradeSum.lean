/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenGradedSoft
public import QED.FourLoop.OpenLine.OpenBare

/-!
# The lower-loop terms of the order-nine open-line sum
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetEFixed (VertexFun EntryLim)
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)

namespace Grades

abbrev Item (n : ℕ) := Fin (entries 9 (n+1)).length

def item (s : Item n) := (entries 9 (n+1)).get s
theorem std (s : Item n) : Standard (item s).rep :=
  standard_of_entry (by decide : 0 < 9) (item s) (List.get_mem ..)

def layout (hn : 0 < n) (s : Item n) : OpenData (item s).rep (loopCount (item s).rep) :=
  let h := std s
  h.layout h.numbering (h.numbering_exists h.numbering (h.loop_pos hn)).choose_spec

theorem layout_phot (hn : 0 < n) (s : Item n) :
    (layout hn s).phot = (std s).numbering := rfl

def cut (s : Item n) (_ : Fin (loopCount (item s).rep)) :=
  -tilt (Index.physical P Φ) (loopCount (item s).rep)

def term (hn : 0 < n) (s : Item n) :=
  (std s).integrand P Φ D (std s).numbering (layout hn s) (item s).grad (cut P Φ s)

/-- The contour integral in its original mass units, before the outer 1/I factor. -/
def value (hn : 0 < n) (s : Item n) := I ^ loopCount (item s).rep * (∫ x, term P Φ D hn s x)

def layer (n : ℕ) (ε : ℝ) : VertexFun :=
  fun p' p μ => Matrix.of fun i j => tranche {P with ε:=ε} Φ D p' p μ i j n

def subtotal (n : ℕ) :=
  if hn : 0 < n then ∑ s : Item n, value P Φ D hn s else 0

theorem layer_eq (n : ℕ) :
    layer P Φ D n = fun ε => ∑ s : Item n,
      onEntry P Φ D (item s).rep (item s).grad ε := by
  funext ε p' p μ
  ext i j
  simp only [layer,Finset.sum_apply,Matrix.sum_apply,Matrix.of_apply,tranche_eq,onEntry]
  exact list_eq_sum ..

variable (hm : 0 < Φ.mass Φ.openLine) (hg : 0 < P.mγ) (hu : 0 < P.Λ)
include hm hg hu

theorem individual (hn : 0 < n) (s : Item n) :
    Integrable (term P Φ D hn s) ∧ Soft (Φ.mass Φ.openLine)
      (onEntry P Φ D (item s).rep (item s).grad) (value P Φ D hn s) :=
  (std s).soft P Φ D (std s).numbering (layout hn s) (item s).grad ((std s).loop_pos hn)
    (layout_phot hn s) (tilt_safe (Index.physical P Φ) hm hg hu _)

theorem layer_soft (n : ℕ) :
    Soft (Φ.mass Φ.openLine) (layer P Φ D n) (subtotal P Φ D n) := by
  by_cases hn : 0 < n
  · rw [layer_eq,subtotal,dite_eq_left hn]
    exact Soft.sum (Y:=fun s => onEntry P Φ D (item s).rep (item s).grad)
      fun s => (individual P Φ D hm hg hu hn s).2
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    let c := I * ((P.e ^ 8 * D.d₁ Φ.openLine 3 * P.e : ℝ):ℂ)
    have he : layer P Φ D 0 = SetEFixed.gammaVertex c := by
      funext ε p' p μ
      ext i j
      rw [layer,Matrix.of_apply,tree_value]
      rfl
    rw [he,subtotal,dite_eq_right hn]
    exact Soft.element hm c

end Grades

end
end QED.OpenCatalogue.Routing
end
