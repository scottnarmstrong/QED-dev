/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCube
public import QED.FourLoop.Quadrature.AdaptiveDepth
public import QED.FourLoop.Statement.OrderNineSimplex

/-!
# The open-sector error can be certified by a finite family of rational binary trees
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section


open OpenCatalogue OpenCatalogue.Routing
open QFT.PowerSimplex QFT.PowerSimplex.Adaptive
open MeasureTheory

abbrev Cells := ∀ s : Grades.NonTree, Tree (Grades.dimension s)

def regularizedEntry (P : Params) (D : Ct) := Grades.bounded P (flavors P) D

namespace Cells

def Valid (T : Cells) (P : Params) (D : Ct) :=
  ∀ s, (T s).Valid (regularizedEntry P D s)

def result (T : Cells) : Disc :=
  ⟨∑ s, (T s).result.a, ∑ s, (T s).result.b, ∑ s, (T s).result.r⟩

theorem center (T : Cells) : T.result.center = ∑ s, (T s).result.center := by
  simp only [result,Disc.center,Rat.cast_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem radius (T : Cells) : (T.result.r:ℝ) = ∑ s, ((T s).result.r:ℝ) := by
  simp only [result,Rat.cast_sum]

variable {P : Params} (hp : Regulated P) (D : Ct)
include hp

theorem continuous (s : Grades.NonTree) : Continuous (regularizedEntry P D s) :=
  (Grades.regular_cube P (flavors P) D hp.hm hp.hγ hp.hΛ s).1

theorem sound {T : Cells} (h : T.Valid P D) : T.result.Covers (openValue P D) := by
  have he : openValue P D = ∑ s, mean (regularizedEntry P D s) :=
    Grades.on_cubes P (flavors P) D hp.hm hp.hγ hp.hΛ hp.he
  rw [Disc.Covers,he,center,radius,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
    Tree.sound (continuous hp D s).continuousOn (h s))

theorem arbitrarily_close {ε : ℝ} (he : 0 < ε) :
    ∃ T : Cells, T.Valid P D ∧ (T.result.r:ℝ) < ε := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (0:ℝ) < ε/1511 by positivity)
  choose T ht hh using fun s => complete (continuous hp D s).continuousOn hr
  refine ⟨T,ht,?_⟩
  simp only [radius,hh,Finset.sum_const,Finset.card_univ,integrals_count,nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith

theorem finite_certificate {ε : ℝ} (he : 0 < ε) :
    ∃ T : Cells, T.Valid P D ∧ T.result.Covers (openValue P D) ∧ (T.result.r:ℝ) < ε := by
  obtain ⟨T,hT,hr⟩ := arbitrarily_close hp D he
  exact ⟨T,hT,sound hp D hT,hr⟩

end Cells

end
end QED.OrderNine
end
